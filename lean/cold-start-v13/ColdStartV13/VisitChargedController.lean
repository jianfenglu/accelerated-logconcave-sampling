import ColdStartV13.VisitRoutingArithmetic

/-!
# Fully charged point-query traversal (prepared root, noise arrays,
# and comparison-variance table)

The runner is the existing §5 controller with finite stored tables,
explicit reference lookup and zero tests, Gaussian acquisition/copying,
shift/geometry/table preparation, and output routing/aggregation.
No precomputation is counted as an oracle; this component takes the
already-built root, the independent noise source and the comparison
variance sequence as explicit inputs. Outer sampling remains separate.
-/

namespace ColdStartV13.VisitChargedController

open Finset Real
open VisitController VisitPackedScope VisitArithmetic VisitDenseArithmetic VisitRuleArithmetic
open VisitVectorArithmetic VisitLocalKernel VisitRoutingArithmetic VisitTableArithmetic
open VisitGrid VisitScales

noncomputable section

def callRef {p d : ℕ} (run : PackedConfig p d → Exec (Result d))
    (cfg : PackedConfig p d) (aw : Addr p × ℝ) : Exec (ℝ × Result d) :=
  (packedReferRun cfg aw.1).thenDo fun found =>
    match found with
    | none => Exec.pure (aw.2,bad d)
    | some child => (run child).thenDo fun ret => Exec.pure (aw.2,ret)

theorem callRef_abstract {p d : ℕ} (run : PackedConfig p d → Exec (Result d))
    (model : Config p d → Result d) (h : ∀ x, (run x).value = model x.abstract)
    (cfg : PackedConfig p d) (aw : Addr p × ℝ) :
    (callRef run cfg aw).value = (aw.2, ((referCfg cfg.abstract aw.1).map model).getD (bad d)) := by
  rw [← packedReferRun_abstract]
  simp only [callRef, Exec.thenDo]
  cases hh : (packedReferRun cfg aw.1).value with
  | none => rfl
  | some c => simpa only [Option.map_some, Option.getD_some, Exec.thenDo, Exec.pure] using
      congrArg (fun y => (aw.2, y)) (h c)

def callOut {p d : ℕ} (run : PackedConfig p d → Exec (Result d))
    (cfg : PackedConfig p d) (new : PackedTable p d) (i : Clock p) : Exec (ℝ × Result d) :=
  (clenshawCurtisRun (2*p) (gridN p) i).thenDo fun w =>
    (packedOutputRun cfg new i).thenDo fun child =>
      (run child).thenDo fun ret => Exec.pure (w,ret)

theorem callOut_abstract {p d : ℕ} (hp : 1 ≤ p) (run : PackedConfig p d → Exec (Result d))
    (model : Config p d → Result d) (h : ∀ x, (run x).value = model x.abstract)
    (cfg : PackedConfig p d) (table : Cube p → Stored p d) (i : Clock p) :
    (callOut run cfg (gridBlock ((allCube p).map table)) i).value =
      (outputWeight p i, model (outputCfg cfg.abstract table i)) := by
  simp only [callOut, Exec.thenDo, Exec.pure, h, packedOutputRun_abstract, outputWeightRun_exact hp]

def chargedStep {p d : ℕ} (q L σ₂ : ℝ) (noise : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (cfg : PackedConfig p d) : Exec (Result d) :=
  (gainRun noise cfg.abstract).thenDo fun G =>
  (loadVector .gaussian (noise cfg.path .shift)).thenDo fun N =>
  (activeRun cfg.row.refs).thenDo fun active =>
  (mapRun (callRef run cfg) active).thenDo fun refs =>
  (packedPrepareRun q L σ₂ cfg refs N G).thenDo fun aux =>
    let new := gridBlock aux.2
    let refTrace := refs.map fun x => x.2.trace
    (taskEqRun cfg.task .decode).thenDo fun decode =>
    if decode then
      (packedOutputRun cfg new 0).thenDo fun child =>
        (run child).thenDo fun ret => Exec.pure { ret with trace := .descend (refTrace ++ [ret.trace]) }
    else
      (mapRun (callOut run cfg new) (List.finRange ((2^p)^2+1))).thenDo fun children =>
        (returnRun cfg.task cfg.row.speed G children).thenDo fun y =>
          Exec.pure ⟨y,none,.descend (refTrace ++ children.map fun x => x.2.trace)⟩

def visitRun {p d : ℕ} (q L : ℝ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (noise : Noise p d) : ℕ → PackedConfig p d → Exec (Result d)
  | 0,cfg => (taskEqRun cfg.task .decode).thenDo fun decode =>
      if decode then Exec.pure ⟨0, some cfg.row.center, .stop⟩
      else Exec.pure ⟨gradient cfg.row.center, none, .gradient⟩
  | k+1,cfg => chargedStep q L (variance k) noise (visitRun q L variance gradient noise k) cfg

def modelStep {p d : ℕ} (q L σ₂ : ℝ) (noise : Noise p d)
    (model : Config p d → Result d) (cfg : Config p d) : Result d :=
  let G := readGain noise cfg
  let ρ := R q (cfg.row.radius*cfg.row.speed)
  let refs := (activeRefs cfg.row).map fun aw => (aw.2, ((referCfg cfg aw.1).map model).getD (bad d))
  let S := accumulate refs +
    (cfg.row.radius * √((VisitShift.endpoint ρ)^2 - σ₂ * (shiftNorm cfg.scope cfg.row)^2)) •
      noise cfg.path .shift
  let table := gridRows q L cfg S G
  let refTrace := refs.map fun x => x.2.trace
  if cfg.task = .decode then
    let answer := model (outputCfg cfg table 0)
    { answer with trace := .descend (refTrace ++ [answer.trace]) }
  else
    let children := (List.finRange ((2^p)^2+1)).map fun i =>
      (outputWeight p i, model (outputCfg cfg table i))
    let y := accumulate children
    ⟨if cfg.task = .auxiliary then y - cfg.row.speed⁻¹ • G else y,
     none, .descend (refTrace ++ children.map fun x => x.2.trace)⟩

theorem chargedStep_exact {p d : ℕ} (hp : 1 ≤ p) (q L σ₂ : ℝ) (noise : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (model : Config p d → Result d)
    (cfg : PackedConfig p d) (h : ∀ x, (run x).value = model x.abstract) :
    (chargedStep q L σ₂ noise run cfg).value = modelStep q L σ₂ noise model cfg.abstract := by
  simp only [chargedStep, Exec.thenDo, taskEqRun, decide_eq_true_eq, gainRun_exact, loadVector_exact,
    activeRun_exact, mapRun_exact, callRef_abstract run model h, packedPrepareRun_exact, prepareRun_exact]
  by_cases ht : cfg.task = .decode
  · have ht' : cfg.abstract.task = .decode := ht
    simp only [ite_eq_left ht, Exec.pure, modelStep, ite_eq_left ht']
    rw [h, packedOutputRun_abstract]
    rfl
  · have ht' : ¬cfg.abstract.task = .decode := ht
    simp only [ite_eq_right ht, Exec.pure, modelStep, ite_eq_right ht']
    simp only [callOut_abstract hp run model h, returnRun_exact]
    rfl

theorem visitRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (noise : Noise p d) (fuel : ℕ) (cfg : PackedConfig p d)
    (hvar : ∀ i < fuel, variance i = ForceTree.noiseVariance (outputWeight p) i) :
    (visitRun q L variance gradient noise fuel cfg).value = visit q L gradient noise fuel cfg.abstract := by
  induction fuel generalizing cfg with
  | zero =>
    cases ht : cfg.task <;> simp [visitRun, taskEqRun, Exec.thenDo, Exec.pure, visit, PackedConfig.abstract, ht]
  | succ k ih =>
    rw [visitRun, chargedStep_exact hp _ _ _ _ _ (visit q L gradient noise k) _]
    · rw [hvar k (Nat.lt_succ_self _)]
      rfl
    · exact fun y => ih y (fun i hi => hvar i (by omega))

end
end ColdStartV13.VisitChargedController
