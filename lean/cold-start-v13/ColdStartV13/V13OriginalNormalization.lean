import ColdStartV13.V13FallbackTransport

/-!
# The actual gradient-only normalization by the given mode and smoothness

The proof may subtract the unknown minimum value, but the oracle
adapter below never evaluates the potential. The affine readout maps
the normalized canonical Gibbs probability back exactly.
-/

namespace ColdStartV13.V13OriginalNormalization

open Real Set MeasureTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.ProxEllipsoid
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (L : ℝ) : ℝ := (√L)⁻¹

def affine (p : E) (L : ℝ) (x : E) : E := p+scale L • x

def normalized (U : E → ℝ) (p : E) (L : ℝ) (x : E) : ℝ :=
  U (affine p L x)-U p

theorem scale_sq {L : ℝ} (hL : 0 < L) : scale L^2 = L⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt hL.le]

theorem scale_pos {L : ℝ} (hL : 0 < L) : 0 < scale L := inv_pos.mpr (Real.sqrt_pos.2 hL)

theorem affine_continuous (p : E) (L : ℝ) : Continuous (affine p L) :=
  continuous_const.add (continuous_id.const_smul _)

theorem normalized_diff {U : E → ℝ} (hD : Differentiable ℝ U) (p : E) (L : ℝ) :
    Differentiable ℝ (normalized U p L) := by
  have hA : Differentiable ℝ (affine p L) := (differentiable_id.const_smul (scale L)).const_add p
  exact (hD.comp hA).sub_const _

theorem normalized_zero (U : E → ℝ) (p : E) (L : ℝ) : normalized U p L 0 = 0 := by
  simp [normalized,affine]

theorem normalized_nonneg {U : E → ℝ} {p : E} (hmode : ∀ x, U p ≤ U x) (L : ℝ) :
    ∀ x, 0 ≤ normalized U p L x := fun x => sub_nonneg.mpr (hmode (affine p L x))

theorem normalized_strong {U : E → ℝ} {m L : ℝ} (hU : StrongConvexOn univ m U)
    (hL : 0 < L) (p : E) : StrongConvexOn univ (m/L) (normalized U p L) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := hU.2 (mem_univ (affine p L x)) (mem_univ (affine p L y)) ha hb hab
  have hmap : a • affine p L x+b • affine p L y = affine p L (a • x+b • y) := by
    unfold affine
    calc
      _ = (a+b) • p+scale L • (a • x+b • y) := by module
      _ = _ := by rw [hab,one_smul]
  rw [hmap] at h
  have hdiff : affine p L x-affine p L y = scale L • (x-y) := by unfold affine; module
  dsimp only at h
  rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_pos hL).le,mul_pow,scale_sq hL] at h
  unfold normalized
  simp only [smul_eq_mul] at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith only [h,congrArg (fun q : ℝ => q*U p) hab]

section Grad

variable [CompleteSpace E]

theorem normalized_gradient {U : E → ℝ} (hD : Differentiable ℝ U) (p : E) (L : ℝ) :
    gradient (normalized U p L) = fun x => scale L • gradient U (affine p L x) := by
  funext x
  apply (toDual ℝ E).injective
  rw [toDual_gradient,map_smul,toDual_gradient]
  have hi : HasFDerivAt (affine p L) (scale L • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul (scale L)).const_add p
  change fderiv ℝ (fun y => (U ∘ affine p L) y-U p) x = _
  rw [((hD (affine p L x)).hasFDerivAt.comp x hi |>.sub_const (U p)).fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul]

theorem normalized_gradient_lip {U : E → ℝ} (hD : Differentiable ℝ U)
    {L : ℝ≥0} (hL : 0 < L) (hg : LipschitzWith L (gradient U)) (p : E) :
    LipschitzWith 1 (gradient (normalized U p L)) := by
  rw [normalized_gradient hD p L]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_pos (by exact_mod_cast hL)).le,
    NNReal.coe_one,one_mul,dist_eq_norm]
  have h := hg.dist_le_mul (affine p L x) (affine p L y)
  rw [dist_eq_norm,dist_eq_norm,show affine p L x-affine p L y = scale L • (x-y) by unfold affine; module,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_pos (by exact_mod_cast hL)).le] at h
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  calc
    _ ≤ scale L * ((L:ℝ)*(scale L*‖x-y‖)) := mul_le_mul_of_nonneg_left h (scale_pos hL').le
    _ = (L:ℝ)*scale L^2*‖x-y‖ := by ring
    _ = _ := by rw [scale_sq hL',mul_inv_cancel₀ hL'.ne',one_mul]

/-- In positive dimension m≤L follows from the two source assumptions,
rather than constraining the users' supplied parameters additionally. -/
theorem original_condition_ge_one [Nontrivial E] {U : E → ℝ} {m : ℝ} {L : ℝ≥0}
    (hU : StrongConvexOn univ m U) (hD : Differentiable ℝ U) (hL : LipschitzWith L (gradient U)) :
    m ≤ L := by
  obtain ⟨y,hy⟩ := exists_ne (0:E)
  have h₁ := strong_gradient_monotone hU hD 0 y
  have h₂ := real_inner_le_norm (gradient U y-gradient U 0) (y-0)
  have h₃ := hL.dist_le_mul y 0
  rw [dist_eq_norm,dist_eq_norm] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg (y-0))
  have hd : 0 < ‖y-(0:E)‖^2 := by rw [sub_zero]; exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  apply (mul_le_mul_iff_left₀ hd).1
  calc
    _ ≤ _ := h₁.trans (h₂.trans h₄)
    _ = _ := by ring

end Grad

section Gibbs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem affine_haar (p : E) {L : ℝ} (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ (volume : Measure E).map (affine p L) = ENNReal.ofReal c • volume := by
  let T : E →L[ℝ] E := scale L • ContinuousLinearMap.id ℝ E
  let q : E → E := fun x => p+x
  have hT : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := by
    simp only [T,ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.coe_id,LinearMap.det_smul,
      LinearMap.det_id,mul_one]
    exact pow_ne_zero _ (scale_pos hL).ne'
  let c := |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹|
  refine ⟨c,abs_pos.mpr (inv_ne_zero hT),?_⟩
  have hQ : Measurable q := measurable_const.add measurable_id
  have hEq : affine p L = q ∘ T := by
    funext x
    simp [affine,q,T]
  have hM : Measure.map T (volume : Measure E) = ENNReal.ofReal c • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT
  rw [hEq,← Measure.map_map hQ T.continuous.measurable,hM,Measure.map_smul _ hQ.aemeasurable]
  unfold q
  rw [map_add_left_eq_self]
  
theorem affine_gibbs {U : E → ℝ} (hU : Continuous U)
    (hI : Integrable (fun x => exp (-U x)) (volume : Measure E)) (p : E) {L : ℝ} (hL : 0 < L) :
    (gibbs (normalized U p L)).map (affine p L) = gibbs U := by
  obtain ⟨c,hc,hMap⟩ := affine_haar p hL
  let F := affine p L
  let Z := partition U
  let k := exp (U p)
  have hZ : 0 < Z := GibbsCurvature.partition_pos hU hI
  have hk : 0 < k := exp_pos _
  have hmeas := (affine_continuous p L).measurable
  have hany (x : E) : exp (-normalized U p L x) = k*exp (-U (F x)) := by
    unfold normalized k F
    rw [← exp_add]; congr 1; ring
  have hD : partition (normalized U p L) = k*c*Z := by
    unfold partition
    simp only [hany,integral_const_mul]
    rw [← integral_map (f:=fun y => exp (-U y)) hmeas.aemeasurable ((hU.neg.rexp).aestronglyMeasurable),
      hMap,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
    unfold Z partition
    ring
  ext s hs
  rw [Measure.map_apply hmeas hs,gibbs,gibbs,tilted_apply_eq_ofReal_integral' _ (hmeas hs),
    tilted_apply_eq_ofReal_integral' _ hs]
  congr 1
  change (∫ x in F ⁻¹' s, exp (-normalized U p L x)/partition (normalized U p L) ∂(volume : Measure E)) =
    (∫ x in s, exp (-U x)/Z ∂(volume : Measure E))
  rw [hD,integral_div,integral_div]
  simp only [hany,integral_const_mul]
  rw [← setIntegral_map (f:=fun y => exp (-U y)) hs (hU.neg.rexp.aestronglyMeasurable)
    hmeas.aemeasurable,hMap,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
  field_simp [hc.ne',hk.ne',hZ.ne']

end Gibbs
end
end ColdStartV13.V13OriginalNormalization
