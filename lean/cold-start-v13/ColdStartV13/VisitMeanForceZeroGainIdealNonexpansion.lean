import ColdStartV13.VisitMeanForceZeroGainIdealStep
import ColdStartV13.VisitCenterWasserstein
import ColdStartV13.VisitMeanForceZeroGainBayes

namespace ColdStartV13.VisitMeanForceZeroGainIdealNonexpansion
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GibbsCurvature ColdStartV13.VisitCenterWasserstein
open ColdStartV13.VisitShift ColdStartV13.GainSkewScalar ColdStartV13.TransportFromLSI
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual ideal chronological kernel is the very same old physical
blend to which the proven posterior nonexpansion applies. No dimensional
assumption is added: if the leaf ambient is trivial the cost is zero. -/
theorem actual {U : E→ℝ} {κ a r R : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr₁ : r≤1) (hR : 0<R) (hR₁ : R≤1/2)
    (hSC : StrongConvexOn (univ : Set E) κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (x y : E) :
    let ρ := gibbs (scaledPotential U a)
    letI : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
    let K := VisitMeanForceZeroGainIdealStep.kernel ρ r R
    primalHalfW2Sq (K x) (K y)≤ENNReal.ofReal (halfQuadraticCost x y) := by
  intro ρ K
  let _ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  let _ : IsMarkovKernel K := VisitMeanForceZeroGainIdealStep.markov ρ hr hR hR₁
  rcases subsingleton_or_nontrivial E with hE | hE
  · let _ : Subsingleton E := hE
    let M := (K x).prod (K y)
    have hM₀ : M.fst=K x := Measure.fst_prod
    have hM₁ : M.snd=K y := Measure.snd_prod
    refine (iInf_le _ ⟨M,hM₀,hM₁⟩).trans ?_
    have hZ (u v : E) : halfQuadraticCost u v=0 := by rw [Subsingleton.elim u v];simp [halfQuadraticCost]
    simp [hZ]
  · let _ : Nontrivial E := hE
    let g := endpoint R
    have hg : 0<g := (local_clock_gain hR hR₁).1
    have hg₁ : g<1 := (local_clock_gain hR hR₁).2.1
    have hvar : R^2+g^2=1 := by
      change R^2+(Real.sqrt (1-R^2))^2=1
      rw [Real.sq_sqrt (by nlinarith only [hR₁,hR,mul_nonneg hR.le (sub_nonneg.mpr hR₁)])]
      ring
    have hblend (u : E) : centerChannel ρ u r (g^2)=K u := by
      have hz : r*Real.sqrt (g^2*(1-g^2))=r*g*R := by
        have hv : 1-g^2=R^2 := by linarith only [hvar]
        rw [hv,←mul_pow,Real.sqrt_sq (mul_nonneg hg.le hR.le),mul_assoc]
      unfold centerChannel blendLaw blend
      rw [hz]
      exact (VisitMeanForceZeroGainBayes.physical_blend ρ u hr hg hR hvar).trans
        (VisitMeanForceZeroGainIdealStep.apply_kernel ρ r R u).symm
    rw [←hblend x,←hblend y]
    exact center_channel_nonexpansive hk ha hr hr₁ (sq_nonneg g)
      (pow_le_one₀ hg.le hg₁.le) hSC (hU.differentiable (by norm_num)) hLip x₀ hmode x y
end
end ColdStartV13.VisitMeanForceZeroGainIdealNonexpansion
#print axioms ColdStartV13.VisitMeanForceZeroGainIdealNonexpansion.actual
