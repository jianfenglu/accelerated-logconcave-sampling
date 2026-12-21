import ColdStartV13.VisitCoefficientHSContraction
import ColdStartV13.VisitCoefficientMatrixTests
/-! The two mixed derivative energies arising from D_A z and D_dotm N
are true Hilbert-Schmidt contractions of the literal marked matrix field. -/
namespace ColdStartV13.VisitCoefficientMixedCosts
open Finset MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockFittedAllSlots ColdStartV13.GainAxisWeightedInverse
open ColdStartV13.VisitCoefficientHSContraction ColdStartV13.VisitCoefficientMatrixTests
open ColdStartV13.ClockAllSlotMatrixProduct
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "W" => V I
local notation "X" => V J
local notation "Op" => W→L[ℝ]W
local notation "K" => Fin (Module.finrank ℝ X)

private theorem reorder {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A→B→C→ℝ) :
    (∑ i,∑ j,∑ k,f i j k)=∑ k,∑ i,∑ j,f i j k := by
  calc
    _ = ∑ i,∑ k,∑ j,f i j k := sum_congr rfl (fun i _ => sum_comm)
    _ = _ := sum_comm

theorem mixed_Dz (F : W→Op) (x : W) (H M : X→L[ℝ]W) (Q : X→L[ℝ]X) :
    (∑ i,∑ j,∑ k,(entry (d F x (H (Q (M.adjoint (basisDir k))))) i j)^2) ≤
      ‖M‖^2 * ∑ l : K,∑ i,∑ j,(entry (d F x (H (Q ((stdOrthonormalBasis ℝ X) l)))) i j)^2 := by
  let A : X→L[ℝ]W := H.comp Q
  let b := EuclideanSpace.basisFun I ℝ
  let c := stdOrthonormalBasis ℝ X
  let L := fun i j => (((EuclideanSpace.proj i : W→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.apply ℝ W (basisDir j)).comp (fderiv ℝ F x))).comp A)
  have hL (i j : I) (v : X) : L i j v=entry (d F x (H (Q v))) i j := rfl
  have h (i j : I) := insertion_bound (L i j) M.adjoint b c (stdOrthonormalBasis ℝ ℝ)
  have he (k : I) : b k=basisDir k := EuclideanSpace.basisFun_apply _ _ _
  calc
    _ ≤ ∑ i,∑ j,‖M‖^2 * ∑ l : K,(entry (d F x (H (Q (c l)))) i j)^2 := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      simpa only [he,Real.norm_eq_abs,sq_abs,ContinuousLinearMap.adjoint.norm_map,hL] using h i j
    _ = _ := by simp only [mul_sum];exact reorder _

theorem mixed_DN (F : W→Op) (x : W) (H M : X→L[ℝ]W) (Q : X→L[ℝ]X) :
    (∑ k : K,∑ i,∑ l : K,((d F x (H (stdOrthonormalBasis ℝ X l)) (M (Q (stdOrthonormalBasis ℝ X k)))) i)^2) ≤
      ‖H‖^2 * ∑ k : K,∑ j,∑ i,((d F x (basisDir j) (M (Q (stdOrthonormalBasis ℝ X k)))) i)^2 := by
  let b := EuclideanSpace.basisFun I ℝ
  let c := stdOrthonormalBasis ℝ X
  let L := fun (k : K) i => (EuclideanSpace.proj i : W→L[ℝ]ℝ).comp
    ((ContinuousLinearMap.apply ℝ W (M (Q (c k)))).comp (fderiv ℝ F x))
  have hL (k : K) (i : I) (v : W) : L k i v=(d F x v (M (Q (c k)))) i := rfl
  have he (j : I) : b j=basisDir j := EuclideanSpace.basisFun_apply _ _ _
  simp only [mul_sum]
  apply sum_le_sum;intro k _
  rw [sum_comm (f:=fun j i => ‖H‖^2 * ((d F x (basisDir j) (M (Q (c k)))) i)^2)]
  apply sum_le_sum;intro i _
  have h := insertion_bound (L k i) H c b (stdOrthonormalBasis ℝ ℝ)
  simpa only [he,Real.norm_eq_abs,sq_abs,mul_sum,hL,c] using h

def v0 (F : W→Op) (x w : W) := ∑ i,(F x w i)^2
def v1 (F : W→Op) (x w : W) := ∑ k,∑ i,((d F x (basisDir k) w) i)^2
def d1s (F : W→Op) (x w : W) := ∑ i,∑ j,(entry (d F x w) i j)^2
def d2s (F : W→Op) (x w : W) := ∑ k,∑ i,∑ j,(entry (dd F x (basisDir k) w) i j)^2

theorem jet_components (F : W→Op) (x w : W) :
    v0 F x w≤fourCost F x w ∧ v1 F x w≤fourCost F x w ∧
      d1s F x w≤fourCost F x w ∧ d2s F x w≤fourCost F x w := by
  have h0 : 0≤v0 F x w := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0≤v1 F x w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0≤d1s F x w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0≤d2s F x w := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change v0 F x w≤v0 F x w+v1 F x w+d1s F x w+d2s F x w ∧ _
  change _ ∧ v1 F x w ≤ v0 F x w+v1 F x w+d1s F x w+d2s F x w ∧
    d1s F x w ≤ v0 F x w+v1 F x w+d1s F x w+d2s F x w ∧
    d2s F x w ≤ v0 F x w+v1 F x w+d1s F x w+d2s F x w
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

omit [DecidableEq I] in
theorem dd_apply (F : W→Op) (x u v : W) (hF : ContDiff ℝ 2 F) :
    dd F x u v = fderiv ℝ (fderiv ℝ F) x v u := by
  let ev := ContinuousLinearMap.apply ℝ Op u
  have h := ev.hasFDerivAt.comp x ((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt
  change fderiv ℝ (ev ∘ fderiv ℝ F) x v = _
  rw [h.fderiv];rfl

omit [DecidableEq I] in
theorem dd_symmetric (F : W→Op) (x u v : W) (hF : ContDiff ℝ 2 F) :
    dd F x u v = dd F x v u := by
  rw [dd_apply F x u v hF,dd_apply F x v u hF]
  exact hF.contDiffAt.isSymmSndFDerivAt (by norm_num) v u

def mixedZ (F : W→Op) (x : W) (H M : X→L[ℝ]W) (Q : X→L[ℝ]X) :=
  ∑ i,∑ j,∑ k,(entry (d F x (H (Q (M.adjoint (basisDir k))))) i j)^2
def mixedN (F : W→Op) (x : W) (H M : X→L[ℝ]W) (Q : X→L[ℝ]X) :=
  ∑ k : K,∑ i,∑ l : K,((d F x (H (stdOrthonormalBasis ℝ X l)) (M (Q (stdOrthonormalBasis ℝ X k)))) i)^2

def evaluate (F : W→Op) (x : W) (H M : X→L[ℝ]W) (z : X) (Q : X→L[ℝ]X) (L χ : ℝ) :=
  L*(d1s F x (H z)+χ^2*∑ k : K,v0 F x (M (Q (stdOrthonormalBasis ℝ X k))))+
    2*(d2s F x (H z)+mixedZ F x H M Q)+mixedN F x H M Q

theorem pointwise_price (F : W→Op) (x : W) (H M : X→L[ℝ]W) (z : X) (Q : X→L[ℝ]X) (L χ : ℝ)
    (hL : 0≤L) (G : (I→ℝ)→ℝ) (p t : ℝ)
    (h0 : Bound (b0 F x) G p t) (h1 : Bound (b1 F x) G p t) (h2 : Bound (b2 F x) G p t) :
    evaluate F x H M z Q L χ ≤
    (L+2)*(4*t^2*(G (H z))^2)+2*‖M‖^2*(∑ k : K,4*t^2*(G (H (Q (stdOrthonormalBasis ℝ X k))))^2)+
    (L*χ^2+‖H‖^2)*(∑ k : K,4*t^2*(G (M (Q (stdOrthonormalBasis ℝ X k))))^2) := by
  let c := stdOrthonormalBasis ℝ X
  let U := fun w : W => 4*t^2*(G w)^2
  have hn (w : W) : fourCost F x w ≤ U w := all_four_charges F x w G p t h0 h1 h2
  have A := jet_components F x (H z)
  have hz1 := A.2.2.1.trans (hn _)
  have hz2 := A.2.2.2.trans (hn _)
  have hv : (∑ k : K,v0 F x (M (Q (c k)))) ≤ ∑ k : K,U (M (Q (c k))) :=
    sum_le_sum fun k _ => (jet_components F x _).1.trans (hn _)
  have hm : mixedZ F x H M Q ≤ ‖M‖^2 * ∑ k : K,U (H (Q (c k))) :=
    (mixed_Dz F x H M Q).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => (jet_components F x _).2.2.1.trans (hn _)) (sq_nonneg _))
  have hg : mixedN F x H M Q ≤ ‖H‖^2 * ∑ k : K,U (M (Q (c k))) :=
    (mixed_DN F x H M Q).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => (jet_components F x _).2.1.trans (hn _)) (sq_nonneg _))
  have hm1 := mul_le_mul_of_nonneg_left hv (sq_nonneg χ)
  have hA := mul_le_mul_of_nonneg_left (add_le_add hz1 hm1) hL
  unfold evaluate
  change L*(d1s F x (H z)+χ^2*∑ k : K,v0 F x (M (Q (c k))))+
    2*(d2s F x (H z)+mixedZ F x H M Q)+mixedN F x H M Q ≤
    (L+2)*U (H z)+2*‖M‖^2*(∑ k : K,U (H (Q (c k))))+
      (L*χ^2+‖H‖^2)*(∑ k : K,U (M (Q (c k))))
  linarith only [hA,hz2,hm,hg]

end
end ColdStartV13.VisitCoefficientMixedCosts
#print axioms ColdStartV13.VisitCoefficientMixedCosts.mixed_Dz
#print axioms ColdStartV13.VisitCoefficientMixedCosts.mixed_DN
#print axioms ColdStartV13.VisitCoefficientMixedCosts.pointwise_price
