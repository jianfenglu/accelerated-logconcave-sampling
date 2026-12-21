import ColdStartV13.VisitDecoderRayReplay
import ColdStartV13.VisitRMS
import ColdStartV13.VisitAuxClock
import ColdStartV13.VisitAuxiliaryContraction

/-! Exact local nodal residual on the real adaptive decoder tape.
The only numerical input is the fixed-entry six-primitive fit on the
actual signed rows. Uniform slice RMS transfers without changing the
budget or discarding any of the retained comparison history. -/
namespace ColdStartV13.VisitDecoderRayResidual

open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitDecoderRayReplay ColdStartV13.VisitDecoderAdaptiveStage ColdStartV13.VisitDecoderRayTape
open ColdStartV13.VisitDecoderTerminalShift ColdStartV13.VisitRecursiveGaussianActual
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitAuxClock
open ColdStartV13.VisitAuxiliaryContraction ColdStartV13.VisitRMS
open ColdStartV13.ImplicitRowMap ColdStartV13.GainActualForwardClock
open scoped ENNReal ProbabilityTheory

noncomputable section
variable {A K s d m : ℕ}

def rayHistoryPair (P : Setup A K s d m) (x : Space d) (j : Fin m)
    (ω : Realization d) : Hist A s d×Pair d :=
  let H := rayRun P x (groupedRead A s d m ω) j.val j.val
  (H,sourceDecoderPair P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic P.cutoff
    (m-(j.val+1)) (by have := P.depth; have := j.isLt; omega) H j.val ω)

attribute [local irreducible] sourceDecoderPair rayRun

set_option maxHeartbeats 500000 in
theorem rayHistoryPair_preserves (P : Setup A K s d m) (x : Space d) (j : Fin m) :
    let H := fun ω => rayRun P x (groupedRead A s d m ω) j.val j.val
    MeasurePreserving (rayHistoryPair P x j) (baseMeasure d)
      (((baseMeasure d).map H).prod ((stdGaussian (Space d)).prod (stdGaussian (Space d)))) := by
  intro H
  let S := stageSet m j.val
  let state := fun v : StagePrefix (s*A) m d S => rayRun P x (fillPrefix S v) j.val j.val
  have hstate := ((measurable_pi_apply j.val).comp (rayRun_measurable P x j.val)).comp
    (fillPrefix_measurable (p:=s*A) (d:=d) S)
  have hno : some j∉S := fun h => (Nat.lt_irrefl j.val) ((stageSet_some j.val j).1 h)
  let k := m-(j.val+1)
  have hd : j.val+(k+1)+1=K/2 := by dsimp [k]; have := P.depth; have := j.isLt; omega
  have hH : state ∘ readPrefix S=H := by
    funext ω
    exact congrArg (fun t : Trace A s d => t j.val) (congrFun (rayRun_through_prefix P x j.val) ω)
  have hMeas : Measurable H :=
    ((measurable_pi_apply j.val).comp (rayRun_measurable P x j.val)).comp
      (actual_grouped_decoder_law (s*A) m d).measurable
  have hG := sourceDecoderPair_measurable P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic
    P.cutoff k hd j.val
  have hJ := adjusted_stage_given_prefix P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic
    P.cutoff k hd j (geometry_path _ _ _ _ _) S hno state hstate id measurable_id
  change (baseMeasure d).map
      (fun ω => ((state ∘ readPrefix S) ω,
        sourceDecoderPair P.prior (geometry_live P j.isLt.le) P.large P.grid P.dyadic P.cutoff
          k hd ((state ∘ readPrefix S) ω) j.val ω)) =
     ((baseMeasure d).map (state ∘ readPrefix S)).prod _ at hJ
  rw [hH] at hJ
  exact ⟨hMeas.prodMk (hG.comp (hMeas.prodMk measurable_id)),hJ⟩

def sourceNodalResidual (P : Setup A K s d m) (j : Fin m)
    (Ystar : Hist A s d×Pair d→Cube (s*A)→Space d)
    (i : Cube (s*A)) (z : Hist A s d×Pair d) : Space d :=
  let C := geometry A K s d j.val
  let q := ColdStartV13.Precision.q A K
  let L := ColdStartV13.Precision.bits A K s
  localRightSide (K:=K) (cfg:=C) z i -
    residual (cubeMatrix q L C) (fun l => P.prior.force A K (cubeWidth q L C l)) (Ystar z) i

theorem sourceNodalResidual_measurable (P : Setup A K s d m) (j : Fin m)
    {Ystar : Hist A s d×Pair d→Cube (s*A)→Space d} (hY : Measurable Ystar) (i : Cube (s*A)) :
    Measurable (sourceNodalResidual P j Ystar i) := by
  let C := geometry A K s d j.val
  let q := ColdStartV13.Precision.q A K
  let L := ColdStartV13.Precision.bits A K s
  let TY := cubeMatrix q L C
  let f (l : Cube (s*A)) := P.prior.force A K (cubeWidth q L C l)
  have hright : Measurable (fun z : Hist A s d×Pair d => localRightSide (K:=K) (cfg:=C) z i) :=
    (measurable_pi_apply i).comp (localRightSide_continuous (K:=K) (cfg:=C)).measurable
  have hforce (l : Cube (s*A)) : Measurable (f l) := by
    have hWidths := live_cube_width (geometry_live P j.isLt.le) P.large P.grid P.dyadic P.cutoff l
    have ha : 0<ColdStartV13.Precision.a A K := ColdStartV13.Precision.a_pos (by have := P.grid; omega)
    have hl := actual_meanForce_lipschitz P.prior.kappa_ge ha P.prior.differentiable P.prior.stronglyConvex
      P.prior.gradientLip P.prior.mode P.prior.mode_min (cubeWidth q L C l) hWidths.1 hWidths.2
    exact hl.continuous.measurable
  have hfeedback : Measurable (fun z : Hist A s d×Pair d => ∑ l, TY i l • f l (Ystar z l)) := by
    apply Finset.measurable_sum
    intro l _
    exact ((hforce l).comp ((measurable_pi_apply l).comp hY)).const_smul (TY i l)
  have hnode : Measurable (fun z => Ystar z i) := (measurable_pi_apply i).comp hY
  exact hright.sub (hnode.sub hfeedback)

/-- An actual selected decoder cube on its own adaptive ray. No stronger
pointwise residual hypothesis is made. The still required premises are
the conditional L² membership and the uniform Gaussian-slice ε₀⁹
fit bound for the literal ordered nodal centers. -/
theorem adaptive_source_nodal_residual (P : Setup A K s d m) (x : Space d) (j : Fin m)
    {Ystar : Hist A s d×Pair d→Cube (s*A)→Space d} (hY : Measurable Ystar)
    (i : Cube (s*A)) :
    let e := ColdStartV13.Precision.ε₀ A K
    let g := sourceNodalResidual P j Ystar i
    let γ := (stdGaussian (Space d)).prod (stdGaussian (Space d))
    (∀ h, MemLp (fun z => g (h,z)) 2 γ) →
    (∀ h, rms γ (fun z => g (h,z))≤e^9) →
    MemLp (g ∘ rayHistoryPair P x j) 2 (baseMeasure d) ∧
      rms (baseMeasure d) (g ∘ rayHistoryPair P x j)≤e^9 := by
  intro e g γ hL hFit
  let H := fun ω => rayRun P x (groupedRead A s d m ω) j.val j.val
  have hH : Measurable H :=
    ((measurable_pi_apply j.val).comp (rayRun_measurable P x j.val)).comp
      (actual_grouped_decoder_law (s*A) m d).measurable
  let : IsProbabilityMeasure ((baseMeasure d).map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).mpr inferInstance
  have hp := rayHistoryPair_preserves P x j
  have he : 0≤e := (ColdStartV13.Precision.ε₀_pos (by have := P.grid; omega)).le
  exact rms_lift_joint_product hp g (sourceNodalResidual_measurable P j hY i) (pow_nonneg he _) hL hFit

end
end ColdStartV13.VisitDecoderRayResidual

#print axioms ColdStartV13.VisitDecoderRayResidual.rayHistoryPair_preserves
#print axioms ColdStartV13.VisitDecoderRayResidual.adaptive_source_nodal_residual
