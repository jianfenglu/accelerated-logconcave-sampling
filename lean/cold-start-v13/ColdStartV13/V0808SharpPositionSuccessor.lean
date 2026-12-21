import ColdStartV13.V0808RetainedFisherRealization
import ColdStartV13.VisitSharpPosition

/-! At each positive physical history step the jointly Borel spatial
score used in the sharp functional is the same conditional position
heat score as in the two-noise Fisher projection. -/
namespace ColdStartV13.V0808SharpPositionSuccessor
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.RandomLengthDisintegration (pastKernel pastLengths pastKernel_eq_frozenPhase)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.PhysicalLengthReplay (observedLengths)
open ColdStartV13.ComparisonEndpointKernels (HistoryLength preNoiseKernel preNoiseKernel_apply_realized)
open ColdStartV13.ComparisonPhaseMeasurable (historyLength_half_eq parameterHeatScore)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.V0808RetainedFisherRealization (retained)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => X×X

private theorem cond_congr (P Q : Measure S) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (eq : P=Q) (y : X) : P.condKernel y=Q.condKernel y := by subst Q; rfl

theorem actual (F : Frame rows q L X) (n : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    {p : ℝ} (hp : 10≤p) (V : X→ℝ) {K : NNReal} (hV : LipschitzWith K (gradient V)) :
    let h := pastLengths (j+1) hist
    let U := fun z : S=>VisitSharpPosition.mark F n ξ V (j+1) (h,p,z)
    let ν := momentumObservedLaw (pastKernel F n ξ (j+1) h) (precisionGain p) (√(1-(precisionGain p)^2))
    MemLp U 2 ν ∧ (∫z,‖U z‖^2 ∂ν)≤canonicalFisher F n ξ V (j+1) h := by
  intro h U ν
  let Q := scheduledPreNoise F n ξ hist j
  let a : HistoryLength j := (pastLengths j hist,observedLengths hist j)
  let b := length (hist j).1 (hist j).2
  let W := VisitSharpPosition.prepared F n ξ j
  have hb : 0<b := length_pos _ _
  have ha : a.2/2=b := historyLength_half_eq j hist
  have ep : W (a,p)=retained Q ξ p := by
    rw [VisitSharpPosition.prepared_apply F n ξ j a hp,preNoiseKernel_apply_realized F n ξ j hist]; rfl
  have hv : ν=momentumObservedLaw (phaseLaw F n ξ hist (j+1)) (precisionGain p) (√(1-(precisionGain p)^2)) := by
    unfold ν
    rw [pastKernel_eq_frozenPhase]
  have hm : ν.map Prod.snd=W.fst (a,p) := by
    rw [hv,Kernel.fst_apply,ep]
    exact V0808RetainedFisherRealization.marginal Q hb ξ (lt_of_lt_of_le (by norm_num) hp)
  have he := Kernel.condKernel_apply_eq_condKernel W (a,p)
  have hh := ae_of_ae_map measurable_snd.aemeasurable (hm.symm ▸ he)
  have eq : U=ᵐ[ν] V0808RetainedFisherRealization.mark Q b ξ p V := by
    filter_upwards [hh] with z hz
    change parameterHeatScore W.condKernel (fun k : (HistoryLength j×ℝ)×X=>(k.1.1.2/2)^2)
      (((a,p),z.2),z.1)+gradient V z.1=
      HeatNoiseScore.logDensityScore ((retained Q ξ p).condKernel z.2) (b^2) z.1+gradient V z.1
    unfold parameterHeatScore
    simp only [ha,ite_eq_left (sq_pos_of_pos hb),hz,cond_congr _ _ ep]
  obtain ⟨m,bound⟩ := V0808RetainedFisherRealization.scheduled F n ξ hist j
    (lt_of_lt_of_le (by norm_num) hp) V hV
  rw [←hv] at m bound
  exact ⟨m.ae_eq eq.symm,(integral_congr_ae (eq.mono (fun _ e=>congrArg (fun x : X=>‖x‖^2) e))).trans_le bound⟩

#print axioms actual
end
end ColdStartV13.V0808SharpPositionSuccessor

#assert_standard_axioms ColdStartV13.V0808SharpPositionSuccessor.actual
