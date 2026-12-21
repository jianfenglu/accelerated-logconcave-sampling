import ColdStartV13.VisitDriverTape
import ColdStartV13.VisitArrayConditioning

/-! Exact alias of the executable moderate driver, split into its
already implemented physical steps and first-leaf decoder. -/
namespace ColdStartV13.VisitDriverReadout
open Real MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitScheduleArithmetic
open ColdStartV13.VisitFullArithmeticCore ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitArithmetic
open ColdStartV13.VisitVectorArithmetic ColdStartV13.VisitController ColdStartV13.VisitRoutingArithmetic
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning
open ColdStartV13.Precision
open scoped ENNReal ProbabilityTheory
noncomputable section

set_option maxHeartbeats 30000
set_option maxRecDepth 350

variable {p d : ℕ}

def phaseCoords (z : Space d×Space d) : State d :=
  (z.1.ofLp,z.2.ofLp)

def phaseFromCoords (z : State d) : Space d×Space d :=
  (toLp 2 z.1,toLp 2 z.2)

@[simp] theorem phaseCoords_from (z : State d) : phaseCoords (phaseFromCoords z)=z := rfl
@[simp] theorem phaseFrom_coords (z : Space d×Space d) : phaseFromCoords (phaseCoords z)=z := rfl

def seed (ω : Realization d) : Space d×Space d :=
  phaseFromCoords ((source ω).firstX,(source ω).firstP)

theorem seed_measurable (d : ℕ) : Measurable (seed (d:=d)) := by
  unfold seed phaseFromCoords
  have hm : Measurable (toLp 2 : Vec d→Space d) := by fun_prop
  exact (hm.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).prodMk
    (hm.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))

def implementedStep (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d) (j : ℕ)
    (z : (Space d×Space d)×Realization d) : Space d×Space d :=
  let f := physicalFrame (k+1) ((source z.2).step p j)
  phaseFromCoords ((physicalCoreRun q L ξ k z.1.1.ofLp z.1.2.ofLp g f.g₁ f.g₂ f.base
    f.fresh f.position f.refresh).value.1)

def bareLeaf (q L : ℝ) (k : ℕ) (g : Vec d→Vec d) (X : Space d) (ω : Realization d) : Space d :=
  let v := decoderFrame k ((source ω).finish p)
  let c := (initialDecoderPaths p k).zip v.base
  toLp 2 ((decodeTraverse q L k X.ofLp v.root g (cacheNoise c v.fresh)).output.getD 0)

def decoderMap (q L e : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (z : (Space d×Space d)×Realization d) : Space d :=
  bareLeaf (p:=p) q L k g z.1.1 z.2+e • toLp 2 ((source z.2).finish p).smooth

theorem physicalList_value_append (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (as bs : List (PhysicalDraws p d)) (z : State d) :
    (runPhysicalList q L ξ k g (as++bs) z).value.1 =
      (runPhysicalList q L ξ k g bs (runPhysicalList q L ξ k g as z).value.1).value.1 := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih => exact ih ((physicalCoreRun q L ξ k z.1 z.2 g a.g₁ a.g₂ a.base
      a.fresh a.position a.refresh).value.1)

theorem frames_succ (H : ℕ) (ω : ℕ→PhysicalSupply p d) (j : ℕ) :
    frames H (j+1) ω = frames H j ω++[physicalFrame H (ω j)] := by
  unfold frames
  rw [List.ofFn_succ_last]
  rfl

attribute [local irreducible] physicalCoreRun physicalFrame decodeTraverse

theorem runPhysicalList_single (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (f : PhysicalDraws p d) (z : State d) :
    (runPhysicalList q L ξ k g [f] z).value.1 =
      (physicalCoreRun q L ξ k z.1 z.2 g f.g₁ f.g₂ f.base f.fresh f.position f.refresh).value.1 := rfl

private theorem oneStep_replay (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d)
    (ω : Blocks d) (j : ℕ) (z : State d) :
    implementedStep (p:=p) q L ξ k g j (phaseFromCoords z,ω (stepBlock j)) =
      phaseFromCoords ((runPhysicalList q L ξ k g
        [physicalFrame (k+1) ((source (mergeTape ω)).step p j)] z).value.1) := by
  let h := fun sourceData : PhysicalSupply p d =>
    let f := physicalFrame (k+1) sourceData
    phaseFromCoords ((physicalCoreRun q L ξ k z.1 z.2 g f.g₁ f.g₂ f.base
      f.fresh f.position f.refresh).value.1)
  have hm : h ((source (ω (stepBlock j))).step p j) = h ((source (mergeTape ω)).step p j) :=
    congrArg h (merge_step ω p j).symm
  exact hm.trans (congrArg phaseFromCoords
    (runPhysicalList_single q L ξ k g _ z).symm)

set_option maxHeartbeats 500000 in
theorem fold_actual (q L ξ : ℝ) (k : ℕ) (g : Vec d→Vec d) (ω : Blocks d) (j : ℕ) :
    foldDriver seed (implementedStep (p:=p) q L ξ k g) j ω =
      phaseFromCoords ((runPhysicalList q L ξ k g
        (frames (k+1) j ((source (mergeTape ω)).step p))
        ((source (mergeTape ω)).firstX,(source (mergeTape ω)).firstP)).value.1) := by
  induction j with
  | zero =>
    simp only [foldDriver,seed,merge_firstX,merge_firstP,frames,List.ofFn_zero,runPhysicalList,Exec.pure]
  | succ j ih =>
    rw [foldDriver,ih,frames_succ,physicalList_value_append]
    exact oneStep_replay q L ξ k g ω j _

set_option maxHeartbeats 500000 in
/-- Exact law of the executable driver, not an output-law certificate.
Only measurability of the named deterministic computations is required;
approximation claims are entirely separate. -/
theorem actual_driver_law (A : ℕ) (ε κ LU : ℝ) (xstar : Vec d) (raw : Vec d→Vec d) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let q' := q A K
    let L := bits A K s
    let θ := ξ A K κ
    let e := ε₀ A K
    let g := fun x => (normalizedOracleRun xstar (sqrt (a A K/LU)) raw x).value
    let T := implementedStep (p:=p) q' L θ k g
    let R := decoderMap (p:=p) q' L e k g
    1≤p →
    (∀ j, Measurable (T j)) → Measurable R →
    (baseMeasure d).map (fun ω =>
      toLp 2 ((scheduledRun A ε κ LU xstar raw (source ω)).value.1)) =
      (blockKernel R ∘ₘ rawStateLaw seed T (steps A K s κ)).map
        (fun z => toLp 2 xstar+sqrt (a A K/LU) • z) := by
  intro s K p k q' L θ e g T R hp hT hR
  have hF : Measurable (fun z : Space d => toLp 2 xstar+sqrt (a A K/LU) • z) := by fun_prop
  rw [← mergeTape_law]
  have hPath (ω : Blocks d) :
      toLp 2 ((scheduledRun A ε κ LU xstar raw (source (mergeTape ω))).value.1) =
        toLp 2 xstar+sqrt (a A K/LU) •
          R (foldDriver seed T (steps A K s κ) ω,ω decoderBlock) := by
    rw [show foldDriver seed T (steps A K s κ) ω =
      phaseFromCoords ((runPhysicalList q' L θ k g
        (frames (k+1) (steps A K s κ) ((source (mergeTape ω)).step p))
        ((source (mergeTape ω)).firstX,(source (mergeTape ω)).firstP)).value.1) from fold_actual ..]
    have hh : k+1=K/2 := by
      have h1 : 2≤K := by
        have hs : 0<s := Nat.pos_of_ne_zero (by intro hs; simp [p,hs] at hp)
        exact (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤s by omega))
      dsimp [k]
      omega
    have hParams : (completeScheduleRun A d ε κ).value =
        (K,s,⟨q A K,a A K,e,bits A K s,θ,steps A K s κ⟩) :=
      completeScheduleRun_exact A d ε κ
    simp only [scheduledRun,Exec.thenDo,hParams]
    unfold runWithParameters
    dsimp only
    change toLp 2 ((moderateScaledRun q' L θ (a A K) LU e k raw
        (frames (K/2) (steps A K s κ) ((source (mergeTape ω)).step p))
        (source (mergeTape ω)).firstX (source (mergeTape ω)).firstP xstar
        (decoderFrame k ((source (mergeTape ω)).finish p))).value.1) = _
    rw [← hh]
    simp only [moderateScaledRun,Exec.thenDo,opDiv,opSqrt,moderateRun,loadVector_exact,Exec.pure,
      decoderCoreRun_exact hp,merge_finish,R,decoderMap,bareLeaf,phaseFromCoords]
    rfl
  have hR' := hR.comp ((foldDriver_measurable (seed_measurable d) hT (steps A K s κ)).prodMk
      (measurable_pi_apply decoderBlock))
  have hm : Measurable (fun ω : Realization d => toLp 2
      ((scheduledRun A ε κ LU xstar raw (source ω)).value.1)) := by
    let C : Realization d→Blocks d := fun ω _ => ω
    have hC : Measurable C := measurable_pi_iff.mpr (fun _ => measurable_id)
    have hEq : (fun ω : Realization d => toLp 2 ((scheduledRun A ε κ LU xstar raw
        (source ω)).value.1)) =
        (fun ω : Blocks d => toLp 2 xstar+sqrt (a A K/LU) •
          R (foldDriver seed T (steps A K s κ) ω,ω decoderBlock)) ∘ C := by
      funext ω
      exact hPath (C ω)
    rw [hEq]
    exact (hF.comp hR').comp hC
  rw [Measure.map_map hm (mergeTape_measurable d)]
  conv_lhs => enter [1,ω]; rw [Function.comp_apply,hPath]
  let read := fun ω : Blocks d => R (foldDriver seed T (steps A K s κ) ω,ω decoderBlock)
  let f := fun z : Space d => toLp 2 xstar+sqrt (a A K/LU) • z
  have hRead : Measurable read := hR'
  change (blockLaw d).map (f ∘ read) = _
  rw [← Measure.map_map (show Measurable f from hF) hRead,
    show (blockLaw d).map read = _ from rawReadout_law (seed_measurable d) hT _ hR]

end
end ColdStartV13.VisitDriverReadout

#print axioms ColdStartV13.VisitDriverReadout.fold_actual
#print axioms ColdStartV13.VisitDriverReadout.actual_driver_law
