import ColdStartV13.SourceGaussianTails
import ColdStartV13.PosteriorEntropyEnvelope

/-! # Finite posterior Fisher information from the paper's polynomial score bound -/
namespace ColdStartV13.PosteriorFisherEnvelope

open MeasureTheory InnerProductSpace Set Filter Function
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.ShiftedPosteriorTransport
open ColdStartV13.SourceGaussianTails ColdStartV13.PosteriorEntropyEnvelope
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_density_derivative {U : E → ℝ} (hU : Differentiable ℝ U) (x : E) :
    fderiv ℝ (normalizedDensity U) x = -(normalizedDensity U x) • fderiv ℝ U x := by
  have he : normalizedDensity U = fun z => (partition U)⁻¹ * Real.exp (-U z) := by
    funext z
    unfold normalizedDensity
    rw [div_eq_mul_inv,mul_comm]
  have h := (((hU x).hasFDerivAt.neg).exp.const_mul (partition U)⁻¹).fderiv
  change fderiv ℝ (fun z => (partition U)⁻¹ * Real.exp (-U z)) x =
    (partition U)⁻¹ • (Real.exp (-U x) • -fderiv ℝ U x) at h
  rw [he,h]
  change (partition U)⁻¹ • (Real.exp (-U x) • -fderiv ℝ U x) = _
  rw [smul_smul,smul_neg,neg_smul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_norm_eq_fderiv_norm (U : E → ℝ) (x : E) :
    ‖gradient U x‖ = ‖fderiv ℝ U x‖ := by
  rw [← toDual_gradient, (toDual ℝ E).norm_map]

omit [MeasurableSpace E] [BorelSpace E] in
theorem gradient_continuous_of_C1 {U : E → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (gradient U) := by
  have he : gradient U = (toDual ℝ E).symm ∘ fderiv ℝ U := by
    funext x
    change gradient U x = (toDual ℝ E).symm (fderiv ℝ U x)
    rw [← toDual_gradient,(toDual ℝ E).symm_apply_apply]
  rw [he]
  exact (toDual ℝ E).symm.continuous.comp (hU.continuous_fderiv (by norm_num))

theorem prior_score_polynomial_of_density_ratio {U : E → ℝ}
    (hU : Differentiable ℝ U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {D : ℝ} {k : ℕ}
    (hRat : ∀ x, ‖fderiv ℝ (normalizedDensity U) x‖ ≤
      (D*(1+‖x‖)^k)*normalizedDensity U x) :
    ∀ x, ‖gradient U x‖ ≤ D*(1+‖x‖)^k := by
  intro x
  have h := hRat x
  have hPos := density_positive hU.continuous hIU x
  rw [normalized_density_derivative hU x,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos hPos,mul_comm (normalizedDensity U x)] at h
  rw [gradient_norm_eq_fderiv_norm]
  exact le_of_mul_le_mul_right h hPos

theorem posterior_fisher_memLp_of_source_tail {U : E → ℝ}
    (hU : ContDiff ℝ 1 U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {C c D : ℝ} {k : ℕ} (hC : 0 < C) (hc : 0 < c) (hD : 0 ≤ D)
    (hTop : ∀ x, normalizedDensity U x ≤ C*Real.exp (-c*‖x‖^2))
    (hRat : ∀ x, ‖fderiv ℝ (normalizedDensity U) x‖ ≤ (D*(1+‖x‖)^k)*normalizedDensity U x)
    {v : ℝ} (hv : 0 < v) (z : E) :
    MemLp (gradient (basePosterior U v z)) 2 (gibbs (basePosterior U v z)) := by
  let A := basePosterior U v z
  have hA : ContDiff ℝ 1 A :=
    hU.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ)))
  have hAI := basePosterior_integrable hU.continuous hIU hv z
  let Z := partition U
  have hZ : 0 < Z := partition_pos hU.continuous hIU
  let K := D+v⁻¹*(1+‖z‖)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDer (x : E) : ‖gradient A x‖ ≤ K*(1+‖x‖)^(k+1) := by
    have h := ((hU.differentiable_one x).hasFDerivAt.add (quadratic_derivative v z x)).fderiv
    change fderiv ℝ A x = fderiv ℝ U x+v⁻¹ • innerSL ℝ (x-z) at h
    rw [gradient_norm_eq_fderiv_norm,h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),innerSL_apply_norm]
    have hscore := prior_score_polynomial_of_density_ratio hU.differentiable_one hIU hRat x
    rw [gradient_norm_eq_fderiv_norm] at hscore
    have hr : 1 ≤ 1+‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hrk : 1 ≤ (1+‖x‖)^k := one_le_pow₀ hr
    have hn : ‖x-z‖ ≤ (1+‖z‖)*(1+‖x‖) := by
      have hh := norm_sub_le x z
      nlinarith only [hh,mul_nonneg (norm_nonneg x) (norm_nonneg z)]
    have hs := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hv.le)
    have hpow : (1+‖x‖)^k ≤ (1+‖x‖)^(k+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hr
    have hpow' : 1+‖x‖ ≤ (1+‖x‖)^(k+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (by positivity) hrk
    have h1 := mul_le_mul_of_nonneg_left hpow hD
    have h2 := mul_le_mul_of_nonneg_left hpow' (show 0 ≤ v⁻¹*(1+‖z‖) by positivity)
    dsimp [K]
    nlinarith only [hscore,hs,h1,h2]
  have hEnv (x : E) : Real.exp (-A x) ≤ (Z*C)*Real.exp (-c*‖x‖^2) := by
    have h := hTop x
    change Real.exp (-U x)/Z ≤ _ at h
    have h' := (div_le_iff₀ hZ).mp h
    have hx : 0 ≤ quadratic v z x := by unfold quadratic; positivity
    calc
      Real.exp (-A x) ≤ Real.exp (-U x) := Real.exp_le_exp.mpr (by dsimp [A,basePosterior]; linarith)
      _ ≤ _ := by convert h' using 1; ring
  obtain ⟨B,hB,hPoly⟩ := polynomial_absorbed_in_gaussian hc ((k+1)*2)
  let G := fun x : E => ((Z*C)*K^2*B)*Real.exp (-(c/2)*‖x‖^2)
  have hG : Integrable G volume := (gaussian_volume_integrable (by positivity : 0<c/2)).const_mul _
  have hPoint (x : E) : ‖Real.exp (-A x)*‖gradient A x‖^2‖ ≤ G x := by
    rw [Real.norm_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hDer x) 2
    rw [mul_pow,← pow_mul] at hh
    calc
      Real.exp (-A x)*‖gradient A x‖^2 ≤
        ((Z*C)*Real.exp (-c*‖x‖^2))*(K^2*(1+‖x‖)^((k+1)*2)) :=
        mul_le_mul (hEnv x) hh (sq_nonneg _) (by positivity)
      _ = ((Z*C)*K^2)*((1+‖x‖)^((k+1)*2)*Real.exp (-c*‖x‖^2)) := by ring
      _ ≤ G x := by
        unfold G
        rw [mul_assoc ((Z*C)*K^2)]
        exact mul_le_mul_of_nonneg_left (hPoly ‖x‖ (norm_nonneg _)) (by positivity)
  have hm : Continuous (gradient A) := gradient_continuous_of_C1 hA
  have hI : Integrable (fun x => Real.exp (-A x)*‖gradient A x‖^2) (volume : Measure E) :=
    hG.mono' (hA.continuous.neg.rexp.mul (hm.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall hPoint)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((integrable_tilted_iff hAI _).mpr hI)

end
end ColdStartV13.PosteriorFisherEnvelope
