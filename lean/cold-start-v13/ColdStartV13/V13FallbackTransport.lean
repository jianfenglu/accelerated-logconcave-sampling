import ColdStartV13.ApproxLMCTransfer

/-!
# Linear change of variables and curvature for the large-κ fallback
-/

namespace ColdStartV13.V13FallbackTransport

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.GibbsCurvature ColdStartV13.ApproxLMCTransfer
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] in
/-- One call to the original gradient suffices for the transformed gradient. -/
theorem rounded_gradient {U : E → ℝ} (hD : Differentiable ℝ U) (T : E →L[ℝ] E) :
    gradient (U ∘ T) = fun x => T.adjoint (gradient U (T x)) := by
  funext x
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_gradient]
  change fderiv ℝ (U ∘ T) x v = inner ℝ (T.adjoint (gradient U (T x))) v
  rw [T.adjoint_inner_left]
  have h := (hD (T x)).hasFDerivAt.comp x T.hasFDerivAt
  rw [h.fderiv,ContinuousLinearMap.comp_apply,← toDual_gradient]
  rfl

omit [FiniteDimensional ℝ E] in
theorem rounded_gradient_lip {U : E → ℝ} (hD : Differentiable ℝ U)
    (hG : LipschitzWith 1 (gradient U)) (T : E →L[ℝ] E) :
    LipschitzWith (‖T‖₊^2) (gradient (U ∘ T)) := by
  rw [rounded_gradient hD]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,← map_sub]
  have h1 := T.adjoint.le_opNorm (gradient U (T x)-gradient U (T y))
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  have h2 := hG.dist_le_mul (T x) (T y)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub] at h2
  have h3 := T.le_opNorm (x-y)
  calc
    _ ≤ ‖T‖*‖gradient U (T x)-gradient U (T y)‖ := h1
    _ ≤ ‖T‖*‖T (x-y)‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ‖T‖*(‖T‖*‖x-y‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = _ := by rw [NNReal.coe_pow,coe_nnnorm,dist_eq_norm]; ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Pullback by an invertible linear map preserves a positive modulus. -/
theorem rounded_strongConvex {U : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hU : StrongConvexOn univ m U) (T : E ≃L[ℝ] E) :
    StrongConvexOn univ (m/(‖T.symm.toContinuousLinearMap‖+1)^2) (U ∘ T) := by
  let b := ‖T.symm.toContinuousLinearMap‖+1
  have hb : 0 < b := by unfold b; positivity
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a c ha hc hab
  have h := hU.2 (mem_univ (T x)) (mem_univ (T y)) ha hc hab
  simp only [Function.comp_apply,map_add,map_smul,smul_eq_mul]
  have hL (w : E) : ‖w‖ ≤ b*‖T w‖ := by
    have hh := T.symm.toContinuousLinearMap.le_opNorm (T w)
    change ‖T.symm (T w)‖ ≤ ‖T.symm.toContinuousLinearMap‖*‖T w‖ at hh
    rw [T.symm_apply_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hL' := pow_le_pow_left₀ (norm_nonneg _) (hL (x-y)) 2
  rw [mul_pow,map_sub] at hL'
  have hC : (m/b^2)/2*‖x-y‖^2 ≤ m/2*‖T x-T y‖^2 := by
    have hh := mul_le_mul_of_nonneg_left hL' (show 0 ≤ m/(2*b^2) by positivity)
    convert hh using 1 <;> field_simp [hb.ne']
  have hC' := mul_le_mul_of_nonneg_left hC (mul_nonneg ha hc)
  change _ ≤ a*U (T x)+c*U (T y)-a*c*(m/2*‖T x-T y‖^2) at h
  exact h.trans (sub_le_sub_left hC' _)

omit [FiniteDimensional ℝ E] in
theorem regularized_gradient {F : E → ℝ} (hD : Differentiable ℝ F) (s : ℝ) :
    gradient (fun x => F x+s*‖x‖^2/2) = fun x => gradient F x+s • x := by
  funext x
  apply (toDual ℝ E).injective
  ext v
  rw [toDual_gradient]
  have h := (hD x).hasFDerivAt.add ((hasFDerivAt_id x).norm_sq.const_mul (s/2))
  have hf : (fun y : E => F y+s*‖y‖^2/2) = F + fun y : E => (s/2)*‖id y‖^2 := by
    funext y
    change F y+s*‖y‖^2/2 = F y+(s/2)*‖y‖^2
    ring
  rw [hf,h.fderiv]
  simp only [add_apply,smul_apply,map_add,map_smul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,smul_eq_mul]
  rw [toDual_gradient]
  simp only [id_eq,toDual_apply_apply,nsmul_eq_mul,Nat.cast_ofNat]
  ring

section Gibbs

variable [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
/-- The constant determinant cancels in the canonical Gibbs normalization. -/
theorem gibbs_linear_pushforward (U : E → ℝ) (hU : Continuous U)
    (hI : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (T : E →L[ℝ] E) (hT : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0) :
    (gibbs (U ∘ T)).map T = gibbs U := by
  let c := |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹|
  let Z := partition U
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero hT)
  have hZ : 0 < Z := partition_pos hU hI
  have hMap : Measure.map T (volume : Measure E) = ENNReal.ofReal c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT
  have hD : partition (U ∘ T) = c*Z := by
    change (∫ x, Real.exp (-U (T x)) ∂(volume : Measure E)) = c*(∫ y, Real.exp (-U y) ∂(volume : Measure E))
    rw [← integral_map (f:=fun y => Real.exp (-U y)) T.continuous.measurable.aemeasurable ((hU.neg.rexp).aestronglyMeasurable),
      hMap,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs,gibbs,gibbs,
    tilted_apply_eq_ofReal_integral' _ (T.continuous.measurable hs),
    tilted_apply_eq_ofReal_integral' _ hs]
  congr 1
  change (∫ x in T ⁻¹' s, Real.exp (-(U ∘ T) x)/partition (U ∘ T) ∂(volume : Measure E)) =
    (∫ y in s, Real.exp (-U y)/Z ∂(volume : Measure E))
  rw [hD,integral_div,integral_div]
  change (∫ x in T ⁻¹' s, Real.exp (-U (T x)) ∂(volume : Measure E))/(c*Z) =
    (∫ y in s, Real.exp (-U y) ∂(volume : Measure E))/Z
  rw [← setIntegral_map (f:=fun y => Real.exp (-U y)) hs (hU.neg.rexp.aestronglyMeasurable) T.continuous.measurable.aemeasurable,
    hMap,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
  field_simp [hc.ne',hZ.ne']

end Gibbs
end
end ColdStartV13.V13FallbackTransport
