import ColdStartV13.StandardAxiomAudit
import ColdStartV13.SourceShiftedPlane

/-! Integrate the source shifted-plane bound over a randomized endpoint. -/
namespace ColdStartV13.KineticRandomShiftedPlane
open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GaussianPosterior
open ColdStartV13.SourceShiftedPlane
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.HeatPosteriorUpper
open scoped ENNReal RealInnerProductSpace ProbabilityTheory MeasureTheory
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- The posterior is represented by the actual variance-parameter
Gaussian kernel used to disintegrate the retained Markov lift. -/
private theorem posterior_kernel_of_variance (p : Measure E) [IsProbabilityMeasure p]
    {v : ℝ} (hv : 0 < v) (z : E) :
    posteriorKernel p (Real.sqrt v) z = HeatEquation.posterior p v z := by
  rw [posteriorKernel_apply]
  unfold HeatEquation.posterior GaussianConvolution.posterior
  rw [Real.sq_sqrt hv.le]

/-- Here Γ is the actual law of (noisy position, moved position).
Only each marginal transport and its positive-time likelihood enter
the plane; the randomized displacement is allowed to vary with both. -/
theorem integrated_random_shifted_plane
    {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hTail : DensityTail (normalizedDensity U))
    {m : ℝ} {L : NNReal} (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1)
    (K : Kernel E E) [IsMarkovKernel K] (g : E→E) :
    let p := gibbs U
    let q := gibbs V
    letI : IsProbabilityMeasure p := gibbs_probability hIU
    let Γ := (heatLaw p v) ⊗ₘ K
    let J := Γ ⊗ₘ (posteriorKernel p (Real.sqrt v)).comap Prod.fst measurable_fst
    let gP := fun a : (E×E)×E => conclusionIntegrand U V ξ v a.2 (g a.2) (a.1.2-a.1.1)
    let l := fun z : E×E =>
      Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
    Integrable gP J → Integrable l Γ → (∫ a, gP a ∂J) ≤ ∫ z, l z ∂Γ := by
  dsimp only
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let : IsProbabilityMeasure (heatLaw p v) := isProbabilityMeasure_heatLaw p v
  let Lp := posteriorKernel p (Real.sqrt v)
  let : IsMarkovKernel Lp := posteriorKernel_markov p (Real.sqrt_pos.mpr hv)
  let Γ := (heatLaw p v) ⊗ₘ K
  let Lp' : Kernel (E×E) E := Lp.comap Prod.fst measurable_fst
  let F := fun a : (E×E)×E => conclusionIntegrand U V ξ v a.2 (g a.2) (a.1.2-a.1.1)
  let l := fun z : E×E =>
    Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
  change Integrable F (Γ ⊗ₘ Lp') → Integrable l Γ → _
  intro hF hl
  change (∫ a, F a ∂(Γ ⊗ₘ Lp')) ≤ ∫ z, l z ∂Γ
  have hFf := (Measure.integrable_compProd_iff hF.aestronglyMeasurable).mp hF
  have hInt : Integrable (fun z => ∫ x, F (z,x) ∂(Lp' z)) Γ :=
    by
      have hK := hF
      rw [Measure.compProd] at hK
      simpa only [Kernel.prodMkLeft_apply,Kernel.const_apply] using hK.integral_compProd
  rw [Measure.integral_compProd hF]
  apply integral_mono_ae hInt hl
  filter_upwards [hFf.1] with z hz
  let : IsProbabilityMeasure (Lp' z) := inferInstance
  have hL : (Lp' z).map id = HeatEquation.posterior p v z.1 := by
    rw [Measure.map_id]
    exact posterior_kernel_of_variance p hv z.1
  have hpv := (HeatEquation.gaussian_density_contDiff_pos p hv).2 z.1
  have hqv := (HeatEquation.gaussian_density_contDiff_pos q hv).2 z.2
  have h := shifted_plane_of_source_tails hU hV hIU hIV hTail hm hSC hLip hv hξ hwindow
    z.1 (z.2-z.1) (X:=id) (G:=g) measurable_id hL hz
  rw [show z.1+(z.2-z.1)=z.2 by abel,Real.log_div hpv.ne' hqv.ne'] at h
  exact h

end
end ColdStartV13.KineticRandomShiftedPlane

#print axioms ColdStartV13.KineticRandomShiftedPlane.integrated_random_shifted_plane

#assert_standard_axioms ColdStartV13.KineticRandomShiftedPlane.integrated_random_shifted_plane
