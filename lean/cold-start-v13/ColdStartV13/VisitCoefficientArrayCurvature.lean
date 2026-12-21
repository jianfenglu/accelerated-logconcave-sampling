import ColdStartV13.VisitCoefficientReadJets
import ColdStartV13.HeatPositiveCurvatureDeBruijn
import ColdStartV13.WeightedRowBochner
/-! §6.2 one-coefficient Bochner under its actual fixed-X law. Its potential
is the standard full-array energy minus the relative Gaussian-mixture log
density of the sufficient read. The upper Hessian constant is exactly 1+p. -/
namespace ColdStartV13.VisitCoefficientArrayCurvature
open MeasureTheory ProbabilityTheory Finset Real InnerProductSpace Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.GaussianConvolution
open ColdStartV13.HeatPositiveCurvatureDeBruijn
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open private actual_negLogDensity_eq from ColdStartV13.HeatPositiveCurvatureDeBruijn
noncomputable section

section Calculus
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def quad (x : E) := ‖x‖^2/2
def diag (P : E→ℝ) (x v : E) := fderiv ℝ (fun y => fderiv ℝ P y v) x v

private theorem quad_hd (x : E) : HasFDerivAt quad (innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).norm_sq.const_mul (1/2:ℝ)
  convert h using 1
  · funext y; change ‖y‖^2/2 = 1/2*‖y‖^2;ring
  · ext z
    simp only [smul_apply,smul_eq_mul,id_eq,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply,innerSL_apply_apply]
    ring

private theorem quad_c : ContDiff ℝ 2 (quad (E:=E)) := (contDiff_norm_sq ℝ).div_const _

theorem quad_diag (x v : E) : diag quad x v = ‖v‖^2 := by
  unfold diag
  simp_rw [(quad_hd _).fderiv]
  have he : (fun y : E => innerSL ℝ y v) = innerSL ℝ v := funext (fun y => real_inner_comm _ _)
  rw [he,(innerSL ℝ v).fderiv,innerSL_apply_apply,real_inner_self_eq_norm_sq]

theorem diag_hessian (P : E→ℝ) (hp : ContDiff ℝ 2 P) (x v : E) :
    diag P x v = fderiv ℝ (fderiv ℝ P) x v v := by
  let ev := ContinuousLinearMap.apply ℝ ℝ v
  have h := ev.hasFDerivAt.comp x
    (((hp.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt)
  unfold diag
  rw [show fderiv ℝ (fun y => fderiv ℝ P y v) x = _ from h.fderiv]
  rfl

theorem diag_comp (P : F→ℝ) (hp : ContDiff ℝ 2 P) (L : E→L[ℝ]F) (x v : E) :
    diag (fun y => P (L y)) x v = diag P (L x) (L v) := by
  have he (y : E) : fderiv ℝ (fun z => P (L z)) y v = fderiv ℝ P (L y) (L v) := by
    rw [show fderiv ℝ (fun z => P (L z)) y = _ from
      (((hp.differentiable (by norm_num) _).hasFDerivAt.comp y L.hasFDerivAt).fderiv)]
    rfl
  have htest : ContDiff ℝ 1 (fun y => fderiv ℝ P y (L v)) :=
    (hp.fderiv_right (by norm_num)).clm_apply contDiff_const
  unfold diag
  simp_rw [he]
  have h := (((htest.differentiable one_ne_zero _).hasFDerivAt).comp x L.hasFDerivAt).fderiv
  change fderiv ℝ ((fun y => fderiv ℝ P y (L v)) ∘ L) x v = _
  rw [h];rfl

theorem diag_sumdiff (P Q R : E→ℝ) (p : ContDiff ℝ 2 P) (q : ContDiff ℝ 2 Q)
    (r : ContDiff ℝ 2 R) (x v : E) :
    diag (fun y => P y-Q y+R y) x v = diag P x v-diag Q x v+diag R x v := by
  let S (f : E→ℝ) := fun y => fderiv ℝ f y v
  have hd (f : E→ℝ) (hf : ContDiff ℝ 2 f) : DifferentiableAt ℝ (S f) x :=
    (((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero x)
  have he : S (fun y => P y-Q y+R y) = fun y => S P y-S Q y+S R y := by
    funext y
    have h := (((p.differentiable (by norm_num) y).hasFDerivAt.sub
      (q.differentiable (by norm_num) y).hasFDerivAt).add (r.differentiable (by norm_num) y).hasFDerivAt).fderiv
    unfold S
    change fderiv ℝ (P-Q+R) y v = _
    rw [h];rfl
  change fderiv ℝ (S _) x v = _
  rw [he]
  change fderiv ℝ (S P-S Q+S R) x v = _
  rw [(((hd P p).hasFDerivAt.sub (hd Q q).hasFDerivAt).add (hd R r).hasFDerivAt).fderiv]
  rfl
end Calculus

variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem read_contraction {β : ℝ} (hb : 0<β) (e : Fin m→ℝ)
    (he : (∑ i, e i^2)=β^2) (v : Y) : ‖normalizedRead β e v‖^2 ≤ ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_prod_type_right]
  apply sum_le_sum
  intro i _
  change (β⁻¹ * ((lift e).adjoint v i))^2 ≤ _
  rw [adjoint_apply_coord,mul_pow]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ e (fun j => v (j,i))
  rw [he] at h
  calc
    _ ≤ (β⁻¹)^2 * (β^2 * ∑ j, v (j,i)^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp [hb.ne']

def arrayV (μ : Measure X) (β : ℝ) (e : Fin m→ℝ) (y : Y) : ℝ :=
  quad y-quad (normalizedRead β e y)+
  smoothedPotential (scaledPrior μ β) (√(1-β^2)) (normalizedRead β e y)

theorem actual_log_density (μ : Measure X) {β : ℝ} (hβ : β^2<1) (e : Fin m→ℝ) (y : Y) :
    arrayV μ β e y = quad y-ell μ β (normalizedRead β e y)-
      Real.log (ColdStartV13.HeatEquation.prefactor X 1) := by
  have h := congrFun (actual_negLogDensity_eq (scaledPrior μ β) (sub_pos.mpr hβ)) (normalizedRead β e y)
  unfold arrayV ell quad
  rw [← h]
  ring

theorem actual_hessian_diagonal (μ : Measure X) [IsProbabilityMeasure μ]
    {β p : ℝ} (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ)
    (he : (∑ i, e i^2)=β^2) (y v : Y) :
    diag (arrayV μ β e) y v ≤ (1+p)*‖v‖^2 := by
  let ν := scaledPrior μ β
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun p : X => β • p) μ by fun_prop)).mpr inferInstance
  have hp1 : 0<1+p := by linarith
  have hv : 0<1-β^2 := by rw [hβ]; exact sub_pos.mpr ((div_lt_one₀ hp1).mpr (by linarith))
  have hS := smoothedPotential_contDiff ν (Real.sqrt_pos.mpr hv)
  let L := normalizedRead (d:=d) β e
  let P := smoothedPotential ν (√(1-β^2))
  have hs : ContDiff ℝ 2 P := hS
  change diag (fun a => quad a-quad (L a)+P (L a)) y v ≤ _
  rw [diag_sumdiff quad (fun a => quad (L a)) (fun a => P (L a)) quad_c (quad_c.comp L.contDiff) (hs.comp L.contDiff),
    diag_comp quad quad_c,diag_comp P hs,quad_diag,quad_diag,diag_hessian P hs]
  have h := posterior_hessian_eq ν (Real.sqrt_pos.mpr hv) (L y) (L v) (L v)
  change fderiv ℝ (fderiv ℝ P) (L y) (L v) (L v) =
    (√(1-β^2)^2)⁻¹ * inner ℝ (L v) (L v) -
    (√(1-β^2)^4)⁻¹ * covarianceBilin (posterior ν (√(1-β^2)) (L y)) (L v) (L v) at h
  have hinv : (1-β^2)⁻¹=1+p := by rw [hβ];field_simp [hp1.ne'];ring
  rw [Real.sq_sqrt hv.le,hinv,real_inner_self_eq_norm_sq] at h
  have hbound := h.trans_le (sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg (L v))))
  have hc : ‖L v‖^2≤‖v‖^2 := read_contraction hb e he v
  nlinarith [mul_le_mul_of_nonneg_left hc hp]
theorem actual_C2 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin m→ℝ) : ContDiff ℝ 2 (arrayV (d:=d) μ β e) := by
  let ν := scaledPrior μ β
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun p : X => β • p) μ by fun_prop)).mpr inferInstance
  let S := smoothedPotential ν (√(1-β^2))
  have hc : ContDiff ℝ 2 S := smoothedPotential_contDiff ν (sqrt_pos.mpr (sub_pos.mpr hβ))
  let L := normalizedRead (d:=d) β e
  exact (quad_c.sub (quad_c.comp L.contDiff)).add (hc.comp L.contDiff)

/-- The regression estimate as the literal double sum required by Bochner's
row theorem, without any covariance, Hessian or precision premise. -/
theorem actual_hessian_coordinates (μ : Measure X) [IsProbabilityMeasure μ]
    {β p : ℝ} (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ)
    (he : (∑ i, e i^2)=β^2) (y : Y) (u : Fin m×Fin d→ℝ) :
    (∑ i, ∑ j, u i*(partialD i (partialD j (arrayV μ β e)) y*u j)) ≤
      (1+p)*∑ i, (u i)^2 := by
  classical
  let W := arrayV μ β e
  let v : Y := WithLp.toLp 2 u
  let B := EuclideanSpace.basisFun (Fin m×Fin d) ℝ
  let T := fderiv ℝ (fderiv ℝ W) y
  have hc : ContDiff ℝ 2 W := actual_C2 μ (by rw [hβ]; apply (div_lt_one₀ (by linarith)).mpr; linarith) e
  have hfull := actual_hessian_diagonal μ hb hp hβ e he y v
  rw [diag_hessian _ hc,EuclideanSpace.real_norm_sq_eq] at hfull
  have hBasis (i : Fin m×Fin d) : B i = basisDir i := EuclideanSpace.basisFun_apply _ _ _
  have hRep : v = ∑ i, u i • B i := by
    simpa only [B,EuclideanSpace.basisFun_repr] using (B.sum_repr v).symm
  have hentry (i j : Fin m×Fin d) :
      partialD i (partialD j W) y=T (basisDir i) (basisDir j) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (basisDir j)
    have h := ev.hasFDerivAt.comp y (((hc.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt)
    change fderiv ℝ (ev ∘ fderiv ℝ W) y (basisDir i) = _
    rw [h.fderiv]; rfl
  have hForm : T v v = (∑ i, ∑ j, u i*(T (basisDir i) (basisDir j)*u j)) := by
    conv_lhs => rw (occs:=.pos [1,2]) [hRep]
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,hBasis,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  change (∑ i, ∑ j, u i*(partialD i (partialD j W) y*u j)) ≤ _
  simp_rw [hentry]
  rw [← hForm]
  exact hfull

end
end ColdStartV13.VisitCoefficientArrayCurvature
#print axioms ColdStartV13.VisitCoefficientArrayCurvature.actual_log_density
#print axioms ColdStartV13.VisitCoefficientArrayCurvature.actual_hessian_diagonal
#print axioms ColdStartV13.VisitCoefficientArrayCurvature.actual_hessian_coordinates
