import ColdStartV13.StandardAxiomAudit
import ColdStartV13.LipschitzHeatIBP

/-! Spatial integration by parts for weighted heat dissipation, retaining
only one weak spatial derivative of the bounded Lipschitz test. -/
namespace ColdStartV13.WeightedHeatSpatialIBP
open Set Filter Topology MeasureTheory InnerProductSpace
open ColdStartV13.RelativeDeBruijn ColdStartV13.LipschitzHeatIBP
open scoped Laplacian NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_c1 {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) :
    ContDiff ℝ 1 (directional g v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg.fderiv_right (m:=1) (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_directional {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v x : E) :
    directional (directional g v) v x = fderiv ℝ (fderiv ℝ g) x v v := by
  have hD := (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have he := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hD.hasFDerivAt
  change HasFDerivAt (directional g v) _ x at he
  exact congrFun (congrArg DFunLike.coe he.fderiv) v

/-- Exact weighted IBP for a normalized or unnormalized density `ρ`
and smooth `g`. The bounded test `f` is only Lipschitz. The three
input integrability terms are just the directional flux, and its two
product-rule summands. -/
theorem weighted_lipschitz_laplacian_ibp (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {g ρ : E → ℝ} (hg : ContDiff ℝ 2 g) (hρ : ContDiff ℝ 1 ρ)
    (ha : ∀ v, Integrable (fun x => ρ x*directional g v x) μ)
    (hb : ∀ v, Integrable (fun x => directional ρ v x*directional g v x) μ)
    (hc : ∀ v, Integrable (fun x => ρ x*directional (directional g v) v x) μ) :
    (∫ x, f x * (ρ x*(Δ g) x) ∂μ) +
        (∫ x, f x*fderiv ℝ ρ x (gradient g x) ∂μ) =
      -(∫ x, ρ x*fderiv ℝ f x (gradient g x) ∂μ) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let flux := fun v x => ρ x*directional g v x
  have hC (v : E) : ContDiff ℝ 1 (flux v) := hρ.mul (directional_c1 hg v)
  have hE (v x : E) : directional (flux v) v x =
      directional ρ v x*directional g v x+ρ x*directional (directional g v) v x := by
    have hh := (hρ.differentiable_one x).hasFDerivAt.mul
      ((directional_c1 hg v).differentiable_one x).hasFDerivAt
    unfold directional
    change (fderiv ℝ (flux v) x) v = _
    rw [show fderiv ℝ (flux v) x = _ from hh.fderiv]
    have hz : directional g v = fun y => fderiv ℝ g y v := rfl
    rw [hz]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hI (v : E) : Integrable (directional (flux v) v) μ :=
    ((hb v).add (hc v)).congr (Filter.Eventually.of_forall fun x => (hE v x).symm)
  have hfI {w : E → ℝ} (hw : Integrable w μ) : Integrable (fun x => f x*w x) μ := by
    refine (hw.norm.const_mul ‖f‖).mono'
      (f.continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_mul (f x) (w x)).le.trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))
  have hdI (v : E) : Integrable (fun x => directional f v x*flux v x) μ := by
    have hm : Measurable (directional f v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ f)
    refine ((ha v).norm.const_mul ((K:ℝ)*‖v‖)).mono'
      (hm.aestronglyMeasurable.mul (ha v).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))) (norm_nonneg _)
  have he (x : E) : (Δ g) x = ∑ i, directional (directional g (b i)) (b i) x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [directional_directional hg, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hpair (w : E → ℝ) (x : E) :
      fderiv ℝ w x (gradient g x) = ∑ i, directional w (b i) x*directional g (b i) x := by
    rw [← toDual_gradient (f:=w) (x:=x)]
    change inner ℝ (gradient w x) (gradient g x) = _
    simp only [directional, ← toDual_gradient (f:=w) (x:=x),
      ← toDual_gradient (f:=g) (x:=x), toDual_apply_apply]
    simpa only [real_inner_comm (gradient g x)] using
      (b.sum_inner_mul_inner (gradient w x) (gradient g x)).symm
  have hStep (v : E) :
      (∫ x, f x*(ρ x*directional (directional g v) v x) ∂μ) +
        (∫ x, f x*(directional ρ v x*directional g v x) ∂μ) =
          -(∫ x, ρ x*(directional f v x*directional g v x) ∂μ) := by
    have hh := directional_lipschitz_ibp μ f hf (hC v) v (ha v) (hI v)
    simp_rw [hE,mul_add] at hh
    rw [integral_add (hfI (hb v)) (hfI (hc v)),add_comm] at hh
    have hh' (x : E) : directional f v x*flux v x =
        ρ x*(directional f v x*directional g v x) := by dsimp [flux]; ring
    simpa only [hh'] using hh
  simp_rw [he,hpair,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hfI (hc (b i))),
    integral_finsetSum _ (fun i _ => hfI (hb (b i)))]
  rw [integral_finsetSum _ (fun i _ => (hdI (b i)).congr (Filter.Eventually.of_forall fun x => by
    dsimp [flux]; ring)),← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hStep (b i)

end
end ColdStartV13.WeightedHeatSpatialIBP

#assert_standard_axioms ColdStartV13.WeightedHeatSpatialIBP.weighted_lipschitz_laplacian_ibp
#print axioms ColdStartV13.WeightedHeatSpatialIBP.weighted_lipschitz_laplacian_ibp
