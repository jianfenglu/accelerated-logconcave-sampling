import ColdStartV13.GibbsCurvature
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import ColdStartV13.StandardAxiomAudit

/-! Isometric coordinate changes preserve the potential's gradient, curvature,
smoothness, and the normalized Gibbs target. No choice of an orthonormal basis
is identified with the canonical coordinate basis. -/
namespace ColdStartV13.V0106Isometry

open InnerProductSpace MeasureTheory Set Real
open ColdStartV13.GibbsCurvature
open scoped ENNReal RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem isometry_strong (e : F ≃ₗᵢ[ℝ] E) {U : E → ℝ} {m : ℝ}
    (h : StrongConvexOn univ m U) : StrongConvexOn univ m (U ∘ e) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hxy := h.2 (x:=e x) (mem_univ _) (y:=e y) (mem_univ _) ha hb hab
  simpa only [Function.comp_apply, map_add, map_smul, ← e.map_sub, e.norm_map] using hxy

variable [CompleteSpace E] [CompleteSpace F]

theorem isometry_gradient (e : F ≃ₗᵢ[ℝ] E) {U : E → ℝ} (h : Differentiable ℝ U) (x : F) :
    gradient (U ∘ e) x = e.symm (gradient U (e x)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := (h (e x)).hasGradientAt.hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt
  convert hd using 1
  ext z
  exact e.symm.inner_map_eq_flip _ _

theorem isometry_gradient_lipschitz (e : F ≃ₗᵢ[ℝ] E) {U : E → ℝ}
    (hD : Differentiable ℝ U) {L : NNReal} (hL : LipschitzWith L (gradient U)) :
    LipschitzWith L (gradient (U ∘ e)) := by
  rw [lipschitzWith_iff_dist_le_mul] at hL ⊢
  intro x y
  simpa only [isometry_gradient e hD, e.symm.isometry.dist_eq, e.isometry.dist_eq] using
    hL (e x) (e y)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
theorem isometry_gibbs (e : F ≃ₗᵢ[ℝ] E) (U : E → ℝ) :
    (gibbs (U ∘ e)).map e = gibbs U := by
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hZ := e.measurePreserving.integral_comp he (fun x => exp (-U x))
  ext s hs
  rw [Measure.map_apply he.measurable hs]
  simp only [gibbs, tilted_apply' _ _ (he.measurable hs), tilted_apply' _ _ hs,
    Function.comp_apply]
  rw [hZ]
  exact e.measurePreserving.setLIntegral_comp_preimage_emb he (fun z => ENNReal.ofReal (exp (-U z) / ∫ x, exp (-U x))) s

end ColdStartV13.V0106Isometry

#assert_standard_axioms ColdStartV13.V0106Isometry.isometry_gradient
#assert_standard_axioms ColdStartV13.V0106Isometry.isometry_gibbs
