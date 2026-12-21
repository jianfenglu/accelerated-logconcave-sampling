import ColdStartV13.StandardAxiomAudit
import ColdStartV13.GainFieldLipschitz
import ColdStartV13.VisitTerminalBetaAppendOldGaussianTame
import ColdStartV13.VisitTerminalBetaFlatFreshLaw
import ColdStartV13.VisitObservedGaussianLower
import ColdStartV13.SourceGaussianTails
import ColdStartV13.GibbsLowerCurvatureTransport

namespace ColdStartV13.V0903OriginalReference
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.EntropyJacobian (normalizedDensity)
open private strongConvex_of_hessian from ColdStartV13.GibbsLowerCurvatureTransport
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open private potential_eq_donor density_eq_exp_potential from ColdStartV13.HeatEquation
noncomputable section

/-- The reference from the manuscript is admissible without supplying separate
tail or regularity assumptions on it. Its normalizing constants define the exact
Haar density of π_{r²}⊗γ⊗γ, not just a log-ratio up to an additive constant. -/
theorem actual {d : ℕ} {U : V (Fin d)→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hs : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hx : ∀x,U x₀≤U x) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    let X := V (Fin d)
    let μ := gibbs (scaledPotential U a)
    let R := density μ (r^2)
    let q := pairDensity (E:=X) R
    let M := ((volume : Measure X).prod volume).prod (volume : Measure X)
    let γ := stdGaussian X
    TameRatio q 1 ∧ ContDiff ℝ 2 q ∧
      ((heatLaw μ (r^2)).prod γ).prod γ=densityLaw M (pairDensity q) := by
  intro X μ R q M γ
  let J := smoothedPotential μ r
  let A : NNReal := ⟨a,ha.le⟩
  have hcurv := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hr hr₁ hs hU.differentiable_one hLip x₀ hx
  let : IsProbabilityMeasure μ := hcurv.1
  have hJ : ContDiff ℝ 2 J := GaussianConvolution.smoothedPotential_contDiff μ hr
  have hm : 0<a/(κ+a) := div_pos ha (by linarith)
  have hLipJ := gradient_lipschitz_of_bounds hJ hm.le ha.le hcurv.2.1
  have hJp : J=HeatEquation.potential μ (r^2) := by rw [potential_eq_donor]; rfl
  have hI : Integrable (fun x=>exp (-J x)) volume := by
    rw [hJp,←density_eq_exp_potential μ (sq_pos_of_pos hr)]
    exact HeatEquation.density_integrable_volume μ (sq_pos_of_pos hr)
  have hJ₁ : ContDiff ℝ 1 J := hJ.of_le (by norm_num)
  have hSC : StrongConvexOn univ (a/(κ+a)) J :=
    strongConvex_of_hessian (hJ.of_le (by norm_num)) hcurv.2.1
  have hDL : LipschitzWith A (fderiv ℝ J) := by
    rw [←toDual_comp_gradient]
    have c := (toDual ℝ X).lipschitz.comp hLipJ
    change LipschitzWith ((1:NNReal)*A) ((toDual ℝ X) ∘ gradient J) at c
    rw [one_mul] at c
    exact c
  obtain ⟨C,c,D,hC,hc,hD,hUp,hDer⟩ :=
    SourceGaussianTails.normalized_gibbs_bounds_of_strongConvex hJ₁ hm hSC hDL hI
  have hR : normalizedDensity J=R := by
    rw [hJp]
    exact HeatDensitySourceTail.heat_potential_density μ (sq_pos_of_pos hr)
  rw [hR] at hUp hDer
  have hv := sq_pos_of_pos hr
  obtain ⟨hRC,hR₀⟩ := HeatEquation.gaussian_density_contDiff_pos μ hv
  obtain ⟨B,b,hB,hb,hLo⟩ := VisitObservedGaussianLower.gaussian_lower μ hv
  have hRt : TameRatio R 1 := ⟨hRC.of_le (by norm_num),C,B,c,b,D,hC,hB,hc,hb,hD,hUp,hLo,hDer⟩
  have hq : ContDiff ℝ 2 q := (hRC.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)
  refine ⟨VisitTerminalBetaAppendOldGaussianTame.source R hRt,hq,?_⟩
  have hY : heatLaw μ (r^2)=densityLaw volume R := HeatTail.heatLaw_eq_densityLaw μ hv
  rw [hY,VisitTerminalBetaFlatFreshLaw.actual volume R hRC.continuous.measurable (fun y=>(hR₀ y).le)]
  exact VisitTerminalBetaFlatFreshLaw.actual _ q hq.continuous.measurable
    (fun z=>mul_nonneg (hR₀ z.1).le (stdDensity_pos z.2).le)

end
end ColdStartV13.V0903OriginalReference
#assert_standard_axioms ColdStartV13.V0903OriginalReference.actual
