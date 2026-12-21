import ColdStartV13.VisitCoefficientMaterialAdjoint
/-! Coordinate-free material row adjoint and the signed coordinate divergence
used by projected Bochner are exactly the same operator. -/
namespace ColdStartV13.VisitCoefficientTwoRows
open MeasureTheory Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientGlobalBochner
open private divergence_cont from ColdStartV13.VisitCoefficientGlobalBochner
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientMaterialAdjoint
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem intrinsic (W : V I→ℝ) (N : V I→V I) (hN : Differentiable ℝ N) (x : V I) :
    rowAdjoint W N x = ColdStartV13.WeightedRowBochner.divergence W (fun i y => N y i) x := by
  let B := EuclideanSpace.basisFun I ℝ
  have hB (i : I) : B i = basisDir i := EuclideanSpace.basisFun_apply _ _ _
  have hRep : N x = ∑ i, (N x i) • B i := by
    simpa only [B,EuclideanSpace.basisFun_repr] using (B.sum_repr (N x)).symm
  have hW : fderiv ℝ W x (N x) = ∑ i, partialD i W x*(N x i) := by
    conv_lhs => rw [hRep]
    simp only [map_sum,map_smul,smul_eq_mul,hB,partialD]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hN' (i : I) : partialD i (fun y => N y i) x = (fderiv ℝ N x (B i)) i := by
    let pr : V I→L[ℝ]ℝ := PiLp.proj 2 (fun _ : I => ℝ) i
    have h := pr.hasFDerivAt.comp x (hN x).hasFDerivAt
    change fderiv ℝ (pr ∘ N) x (basisDir i) = _
    rw [h.fderiv,←hB]
    rfl
  unfold rowAdjoint ColdStartV13.ClockWeightedDivergence.divergence
    ColdStartV13.WeightedRowBochner.divergence ColdStartV13.WeightedRowBochner.adjoint
  rw [hW,Finset.sum_sub_distrib,LinearMap.trace_eq_matrix_trace ℝ B.toBasis]
  congr 1
  change (∑ i, _) = _
  apply sum_congr rfl; intro i _
  rw [hN']
  change (LinearMap.toMatrix B.toBasis B.toBasis _) i i = _
  rw [LinearMap.toMatrix_apply]
  rfl

def assemble {J : Type*} [Fintype J] (C : Matrix I J ℝ) (f : J→V I→ℝ) (x : V I) : V I :=
  WithLp.toLp 2 (fun i => projected C f i x)

omit [DecidableEq I] in
theorem diff_assemble {J : Type*} [Fintype J] (C : Matrix I J ℝ) (f : J→V I→ℝ)
    (hf : ∀ a, Differentiable ℝ (f a)) : Differentiable ℝ (assemble C f) := by
  have hd (i : I) : Differentiable ℝ (projected C f i) :=
    Differentiable.fun_sum (fun a _ => (hf a).const_mul _)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.differentiable.comp
    (differentiable_pi.2 hd)

omit [DecidableEq I] in
theorem adjoint_sub (W : V I→ℝ) (N M : V I→V I) (hN : Differentiable ℝ N)
    (hM : Differentiable ℝ M) (x : V I) :
    rowAdjoint W (N-M) x = rowAdjoint W N x-rowAdjoint W M x := by
  change fderiv ℝ W x (N x-M x)-traceOp (fderiv ℝ (N-M) x) = _
  rw [map_sub,fderiv_sub (hN x) (hM x),map_sub]
  change _ = (_-traceOp (fderiv ℝ N x))-(_-traceOp (fderiv ℝ M x))
  abel

variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

def liftMatrix (h : Fin m→ℝ) : Matrix (Fin m×Fin d) (Fin d) ℝ :=
  fun i a => if a=i.2 then h i.1 else 0

theorem liftMatrix_apply (h : Fin m→ℝ) (f : Y→X) (y : Y) :
    assemble (liftMatrix h) (fun a x => f x a) y = lift h (f y) := by
  ext i
  change (∑ a, (if a=i.2 then h i.1 else 0) * f y a) = _
  simp [ite_mul, lift_apply]

theorem first_assemble {J : Type*} [Fintype J] (C : Matrix (Fin m×Fin d) J ℝ)
    (F : J→Y→ℝ) (hF : ∀ a, Differentiable ℝ (F a)) (y v : Y) :
    fderiv ℝ (assemble C F) y v =
      assemble C (fun a x => fderiv ℝ (F a) x v) y := by
  ext i
  let pr : Y→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Fin m×Fin d => ℝ) i
  have hc := pr.hasFDerivAt.comp y ((diff_assemble C F hF y).hasFDerivAt)
  have hd := HasFDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    ((hF a y).hasFDerivAt.const_mul (C i a)))
  have hcoord : (pr ∘ assemble C F) = fun t => ∑ a, C i a*F a t := rfl
  rw [hcoord] at hc
  have hh := congrArg (fun L : Y→L[ℝ]ℝ => L v) (hc.unique hd)
  change pr ((fderiv ℝ (assemble C F) y) v) = ∑ a, C i a * ((fderiv ℝ (F a) y) v)
  simpa only [ContinuousLinearMap.comp_apply,_root_.sum_apply,smul_apply,smul_eq_mul] using hh

theorem exact_two_fields {J : Type*} [Fintype J] (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ)
    (C : Matrix (Fin m×Fin d) J ℝ) (F : J→Y→ℝ) (hF : ∀ a, Differentiable ℝ (F a)) :
    let N := assemble C F
    let w := ColdStartV13.VisitCoefficientMaterialLaw.velocity μ β e h
    let f := fun a x => fderiv ℝ (F a) x (w x)
    let g := fun (a : Fin d) (x : Y) => (Q μ β (normalizedRead β e x) ((lift e).adjoint (N x))) a
    correctedRow μ β e h N = assemble C f - assemble (liftMatrix h) g := by
  intro N w f g
  funext x
  change fderiv ℝ (assemble C F) x (w x) - lift h _ = assemble C f x - assemble (liftMatrix h) g x
  rw [first_assemble C F hF]
  congr 1
  exact (liftMatrix_apply h (fun y => Q μ β (normalizedRead β e y) ((lift e).adjoint (N y))) x).symm

theorem liftMatrix_norm (h : Fin m→ℝ) (v : Fin d→ℝ) :
    (∑ i : Fin m×Fin d, (∑ a, liftMatrix h i a * v a)^2) =
      (∑ j, h j^2) * ∑ a, v a^2 := by
  simp [liftMatrix,ite_mul,Fintype.sum_prod_type,mul_pow,← mul_sum,sum_mul]

/-- One row of the material derivative costs a sum of just two projected
Bochner integrals and the B transport price, rather than an ambient derivative. -/
theorem two_row_l2 {J K : Type*} [Fintype J] [Fintype K]
    (μ : Measure X) [IsProbabilityMeasure μ] {β p : ℝ}
    (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (C : Matrix (Fin m×Fin d) J ℝ) (D : Matrix (Fin m×Fin d) K ℝ) (c b : ℝ)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a*v a)^2) ≤ c^2 * ∑ a, (v a)^2)
    (hD : ∀ v : K→ℝ, (∑ i, (∑ a, D i a*v a)^2) ≤ b^2 * ∑ a, (v a)^2)
    (f : J→Y→ℝ) (g : K→Y→ℝ) (B : Y→ℝ) (hf : ∀ a,ContDiff ℝ 2 (f a))
    (hg : ∀ a,ContDiff ℝ 2 (g a))
    (f2 : ∀ a, Integrable (fun x => (f a x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (df2 : ∀ a, Integrable (fun x => ‖fderiv ℝ (f a) x‖^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (g2 : ∀ a, Integrable (fun x => (g a x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (dg2 : ∀ a, Integrable (fun x => ‖fderiv ℝ (g a) x‖^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (B2 : Integrable (fun x => (B x)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (Bm : AEStronglyMeasurable B (sourceRetainedJoint μ (axis β e) β).fst) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let W := arrayV μ β e
    let U := fun x => B x-rowAdjoint W (assemble C f-assemble D g) x
    Integrable (fun x => (U x)^2) law ∧
      (∫ x,(U x)^2 ∂law) ≤ 3*((∫ x,(B x)^2 ∂law)+(∫ x,cost C (1+p) c f x ∂law)+
        (∫ x,cost D (1+p) b g x ∂law)) := by
  intro law W U
  have hβ' : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hW := actual_C2 (m:=m) μ hβ' e
  let R := fun x => ColdStartV13.WeightedRowBochner.divergence W (projected C f) x
  let P := fun x => ColdStartV13.WeightedRowBochner.divergence W (projected D g) x
  obtain ⟨hR2,hRC⟩ := source_projected_bochner μ hb hp hβ e he C c hC f hf f2 df2
  obtain ⟨hP2,hPC⟩ := source_projected_bochner μ hb hp hβ e he D b hD g hg g2 dg2
  have hRc : Continuous R := divergence_cont W hW _ (fun i => ContDiff.sum (fun a _ => contDiff_const.mul (hf a)))
  have hPc : Continuous P := divergence_cont W hW _ (fun i => ContDiff.sum (fun a _ => contDiff_const.mul (hg a)))
  have hF := diff_assemble C f (fun a => (hf a).differentiable (by norm_num))
  have hG := diff_assemble D g (fun a => (hg a).differentiable (by norm_num))
  have hU : U = fun x => B x-(R x-P x) := by
    funext x
    dsimp only [U]
    rw [adjoint_sub W _ _ hF hG,intrinsic W _ hF,intrinsic W _ hG]
    rfl
  have hm : AEStronglyMeasurable U law := by
    rw [hU]; exact Bm.sub (hRc.aestronglyMeasurable.sub hPc.aestronglyMeasurable)
  let Z := fun x => 3*((B x)^2+(R x)^2+(P x)^2)
  have hZi : Integrable Z law := ((B2.add hR2).add hP2).const_mul 3
  have hUZ (x : Y) : (U x)^2 ≤ Z x := by
    rw [hU];dsimp only [Z]
    nlinarith [sq_nonneg (B x+R x),sq_nonneg (B x-P x),sq_nonneg (R x+P x)]
  have hUi : Integrable (fun x => (U x)^2) law := hZi.mono' (hm.pow 2)
    (ae_of_all _ (fun x => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hUZ x)))
  refine ⟨hUi,(integral_mono hUi hZi hUZ).trans ?_⟩
  change (∫ x,3*((B x)^2+(R x)^2+(P x)^2) ∂law) ≤ _
  have hs : Integrable (fun x => (B x)^2+(R x)^2) law := B2.add hR2
  have ht : Integrable (fun x => (P x)^2) law := hP2
  have hB : Integrable (fun x => (B x)^2) law := B2
  have hR : Integrable (fun x => (R x)^2) law := hR2
  rw [integral_const_mul,integral_add hs ht,integral_add hB hR]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hRC) hPC) (by norm_num)

end
end ColdStartV13.VisitCoefficientTwoRows
#print axioms ColdStartV13.VisitCoefficientTwoRows.intrinsic
#print axioms ColdStartV13.VisitCoefficientTwoRows.exact_two_fields
#print axioms ColdStartV13.VisitCoefficientTwoRows.two_row_l2
