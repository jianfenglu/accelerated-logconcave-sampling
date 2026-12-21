import ColdStartV13.ActualHeatGapSmoothing
import ColdStartV13.PosteriorFisherEnvelope

/-! # V13 Eqs. (shifted-plane) and (gap-heat) under the manuscript's tails
The numerator's Gaussian upper envelope and polynomial derivative ratio
are the regularity required by the actual comparison law. The reference
only needs strong convexity and a Lipschitz derivative. Posterior entropy,
moments, Fisher information and finite conjugate are derived, not supplied.
-/
namespace ColdStartV13.SourceShiftedPlane

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsMode ColdStartV13.HeatEquation
open ColdStartV13.HeatFlowVelocity ColdStartV13.EntropyJacobian ColdStartV13.ScoreAlgebra
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.ShiftedPlane
open ColdStartV13.PosteriorGaussianJets ColdStartV13.ActualGaussianSubgradient
open ColdStartV13.ActualShiftedPlane ColdStartV13.ActualHeatGapSmoothing
open ColdStartV13.PosteriorFisherEnvelope ColdStartV13.PosteriorEntropyEnvelope
open ColdStartV13.SourceGaussianTails
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- Exactly the numerator regularity type described in the manuscript. -/
def DensityTail (p : E → ℝ) : Prop :=
  ∃ C c D : ℝ, ∃ k : ℕ, 0 < C ∧ 0 < c ∧ 0 ≤ D ∧
    (∀ x, p x ≤ C*Real.exp (-c*‖x‖^2)) ∧
    (∀ x, ‖fderiv ℝ p x‖ ≤ (D*(1+‖x‖)^k)*p x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem finite_conjugate_of_strong_convex {V : E → ℝ} {m : ℝ}
    (hm : 0 < m) (hV : Continuous V) (hSC : StrongConvexOn (univ : Set E) m V)
    (g : E) : finiteConjugate V g := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hV hSC
  refine ⟨inner ℝ g y-V y+‖g‖^2/m,?_⟩
  rintro _ ⟨x,rfl⟩
  have h := mode_quadratic hSC y hy x
  have cq := quadratic_displacement_bound (show 0 < 2/m by positivity) (-g) (x-y)
  have hh : inner ℝ g (x-y)-m/4*‖x-y‖^2 ≤ ‖g‖^2/m := by
    rw [inner_neg_left,norm_neg] at cq
    field_simp [hm.ne'] at cq ⊢
    nlinarith only [cq]
  rw [inner_sub_right] at hh
  linarith only [h,hh]

theorem shifted_plane_of_source_tails {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : E → ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hTail : DensityTail (normalizedDensity U))
    {m : ℝ} {L : NNReal} (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (z w : E)
    {X G : Ω → E} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs U) v z)
    (hi : Integrable (fun ω => conclusionIntegrand U V ξ v (X ω) (G ω) w) μ) :
    (∫ ω, conclusionIntegrand U V ξ v (X ω) (G ω) w ∂μ) ≤
      Real.log (density (gibbs U) v z / density (gibbs V) v (z+w)) := by
  obtain ⟨C,c,D,k,hC,hc,hD,hTop,hRat⟩ := hTail
  have hd : ContDiff ℝ 1 (normalizedDensity U) :=
    (Real.contDiff_exp.comp hU.neg).div_const _
  have hUJ := gaussian_jet_of_polynomial_ratio hd (density_positive hU.continuous hIU)
    hC hc hD k hTop hRat
  have hVJ := normalized_gibbs_jet_of_strongConvex hV hm hSC hLip hIV
  have hA := posterior_jet_bound hU.continuous hIU hUJ hv z
  have hB := shifted_posterior_jet_bound hV.continuous hIV hVJ hv z w
  have hAc : Continuous (basePosterior U v z) := hU.continuous.add (quadratic_continuous v z)
  have hV' : Continuous (fun x => V (x+w)) := hV.continuous.comp (continuous_id.add continuous_const)
  have hBc : Continuous (shiftedPosterior V v z w) := hV'.add (quadratic_continuous v z)
  have hUI := gibbs_potential_integrable_of_jet hAc
    (basePosterior_integrable hU.continuous hIU hv z) hA
  have hVI := gibbs_potential_integrable_of_jet hBc
    (basePosterior_integrable hV' (hIV.comp_add_right w) hv z) hB
  have hF := posterior_fisher_memLp_of_source_tail hU hIU hC hc hD hTop hRat hv z
  exact shifted_plane_actual hU.differentiable_one hV.continuous hIU hIV hUJ hVJ
    hv hξ hwindow z w hUI hVI hF hX hL
    (Filter.Eventually.of_forall fun _ => finite_conjugate_of_strong_convex hm hV.continuous hSC _) hi

theorem gap_heat_of_source_reference {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {m : ℝ} {L : NNReal} (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V)
    (hLip : LipschitzWith L (fderiv ℝ V))
    {v ξ : ℝ} (hv : 0 < v) (hξ : 0 < ξ) (hwindow : 2*ξ*v ≤ 1) (z : E)
    {X G : Ω → E} (hX : Measurable X)
    (hL : μ.map X = posterior (gibbs V) v z)
    (hG : Integrable G μ) (hD : MemLp (fun ω => G ω-gradient V (X ω)) 2 μ)
    (hB : Integrable (fun ω => forceGap V (X ω) (gradient V (X ω)) (G ω) ξ) μ) :
    finiteConjugate (heatPotential (gibbs V) v) (∫ ω, G ω ∂μ) ∧
      forceGap (heatPotential (gibbs V) v) z (gradient (heatPotential (gibbs V) v) z)
        (∫ ω, G ω ∂μ) ξ ≤
      2*(∫ ω, forceGap V (X ω) (gradient V (X ω)) (G ω) ξ ∂μ) := by
  obtain ⟨C,c,D,hC,hc,hD',hTop,hRat⟩ := normalized_gibbs_bounds_of_strongConvex hV hm hSC hLip hIV
  have hVJ := normalized_gibbs_jet_of_strongConvex hV hm hSC hLip hIV
  have hA := posterior_jet_bound hV.continuous hIV hVJ hv z
  have hAc : Continuous (basePosterior V v z) := hV.continuous.add (quadratic_continuous v z)
  have hAI := basePosterior_integrable hV.continuous hIV hv z
  have hVI := gibbs_potential_integrable_of_jet hAc hAI hA
  have hVB (w : E) :
      Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)) := by
    have hV' : Continuous (fun x => V (x+w)) := hV.continuous.comp (continuous_id.add continuous_const)
    have hBc : Continuous (shiftedPosterior V v z w) := hV'.add (quadratic_continuous v z)
    have hB := shifted_posterior_jet_bound hV.continuous hIV hVJ hv z w
    exact gibbs_potential_integrable_of_jet hBc
      (basePosterior_integrable hV' (hIV.comp_add_right w) hv z) hB
  have hF := posterior_fisher_memLp_of_source_tail hV hIV hC hc hD' hTop hRat hv z
  let : IsProbabilityMeasure (gibbs (basePosterior V v z)) := gibbs_probability hAI
  have hXV := base_posterior_position_memLp hIV hv z
  have hPrior := prior_score_memLp_of_posterior hV.differentiable_one hXV v z hF
  have hPriorI := hPrior.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hS : Integrable (gradient V) (posterior (gibbs V) v z) := by
    rw [actual_base_posterior hIV hv z]
    exact hPriorI
  exact gap_heat_actual hV.differentiable_one hLip hIV hVJ hv hξ hwindow z
    hVI hVB hF hX hL hS hG hD
    (Filter.Eventually.of_forall fun _ => finite_conjugate_of_strong_convex hm hV.continuous hSC _) hB

end
end ColdStartV13.SourceShiftedPlane
