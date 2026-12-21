import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitJointPhaseDensityEnvelope

namespace ColdStartV13.VisitDensitySecondRatio
open MeasureTheory Set
open ColdStartV13.VisitJointPhaseDensityEnvelope (heat_density_polynomial_spatial_ratios)
open ColdStartV13.VisitComplementDensity ColdStartV13.HeatEquation ColdStartV13.HeatTail
open scoped NNReal ENNReal
noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedAddCommGroup (E→L[ℝ]F) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : NormedSpace ℝ (E→L[ℝ]F) :=
  ContinuousLinearMap.toNormedSpace

/-- A unit-diagonal estimate for a symmetric Hessian gives a full
operator bound by polarization without a dimension factor. -/
theorem bilinear_bound_of_diagonal (B : S →L[ℝ] S →L[ℝ] ℝ) {D : ℝ}
    (hD : 0≤D) (hs : ∀ x y, B x y = B y x)
    (h : ∀ e, ‖e‖=1 → |B e e| ≤ D) : ‖B‖ ≤ 2*D := by
  have hDiag (x : S) : |B x x| ≤ D*‖x‖^2 := by
    by_cases hx : x=0
    · simp [hx]
    · let y := ‖x‖⁻¹ • x
      have hnx : 0<‖x‖ := norm_pos_iff.mpr hx
      have hY : ‖y‖=1 := by
        dsimp [y]
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),inv_mul_cancel₀ hnx.ne']
      have he : x=‖x‖ • y := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hnx.ne',one_smul]
      have heq : B x x = ‖x‖^2*B y y := by
        calc
          _ = B (‖x‖ • y) (‖x‖ • y) := congrArg₂ (fun a b => B a b) he he
          _ = _ := by simp [pow_two,mul_assoc]
      rw [heq,abs_mul,abs_of_nonneg (sq_nonneg _)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (h y hY) (sq_nonneg ‖x‖)
  have hUnit (x y : S) (hx : ‖x‖=1) (hy : ‖y‖=1) : |B x y| ≤ 2*D := by
    have hpol : 4*B x y = B (x+y) (x+y)-B (x-y) (x-y) := by
      simp only [map_add,map_sub,add_apply,sub_apply,hs y x]
      ring
    have hSum : ‖x+y‖ ≤ 2 := by linarith only [norm_add_le x y,hx,hy]
    have hSub : ‖x-y‖ ≤ 2 := by linarith only [norm_sub_le x y,hx,hy]
    have h₁ := (hDiag (x+y)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hSum 2) hD)
    have h₂ := (hDiag (x-y)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hSub 2) hD)
    have hA := abs_sub_le (B (x+y) (x+y)) 0 (B (x-y) (x-y))
    rw [sub_zero,zero_sub,abs_neg,← hpol,abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))] at hA
    simp only [show (2:ℝ)^2 = 4 by norm_num] at h₁ h₂
    linarith only [hA,h₁,h₂]
  apply B.opNorm_le_bound (by positivity)
  intro x
  apply (B x).opNorm_le_bound (by positivity)
  intro y
  rw [Real.norm_eq_abs]
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hxP : 0<‖x‖ := norm_pos_iff.mpr hx
  have hyP : 0<‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖u‖=1 := by dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hxP.le),inv_mul_cancel₀ hxP.ne']
  have hv : ‖v‖=1 := by dsimp [v]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hyP.le),inv_mul_cancel₀ hyP.ne']
  have hX : x=‖x‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hxP.ne',one_smul]
  have hY : y=‖y‖ • v := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hyP.ne',one_smul]
  have he : B x y = (‖x‖*‖y‖)*B u v := by
    calc
      _ = B (‖x‖ • u) (‖y‖ • v) := congrArg₂ (fun a b => B a b) hX hY
      _ = _ := by simp only [map_smul,smul_apply,smul_eq_mul]; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖*‖y‖)]
  calc
    _ ≤ (‖x‖*‖y‖)*(2*D) := mul_le_mul_of_nonneg_left (hUnit u v hu hv) (by positivity)
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Gaussian convolution has first and full second pointwise
density ratio growth; the latter is operator-valued, not only diagonal. -/
theorem heat_full_second_ratio (ρ : Measure E) [IsProbabilityMeasure ρ] {a b : ℝ}
    (ha : 0<a) (hab : a≤b) :
    ∃ C>0,∀ v∈Icc a b,∀ y,‖fderiv ℝ (density ρ v) y‖≤C*(1+‖y‖)*density ρ v y ∧
      ‖fderiv ℝ (fderiv ℝ (density ρ v)) y‖≤C*(1+‖y‖)^2*density ρ v y := by
  obtain ⟨C,hC,h⟩ := heat_density_polynomial_spatial_ratios ρ ha hab
  refine ⟨2*C,by positivity,fun v hv y=>?_⟩
  have hpos : 0<v := ha.trans_le hv.1
  obtain ⟨hC2,hP⟩ := gaussian_density_contDiff_pos ρ hpos
  have hPos := (hP y).le
  refine ⟨((h v hv y).1).trans (by
    gcongr
    linarith only [hC]),?_⟩
  have hh := bilinear_bound_of_diagonal (fderiv ℝ (fderiv ℝ (density ρ v)) y)
    (D:=C*(1+‖y‖)^2*density ρ v y) (by positivity) (fun x z =>
      (hC2.contDiffAt.isSymmSndFDerivAt (by simp)) x z) (h v hv y).2
  exact hh.trans_eq (by ring)

#print axioms bilinear_bound_of_diagonal
#print axioms heat_full_second_ratio
end
end ColdStartV13.VisitDensitySecondRatio
