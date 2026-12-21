import ColdStartV13.VisitCoefficientNativeFieldJets
/-! The actual restricted directional Jacobians of both matrix rows sum to
the tensor costs in the mark table, dimension free. -/
namespace ColdStartV13.VisitCoefficientNativeCost
open Finset InnerProductSpace MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientTwoRows ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.GainAxisWeightedInverse ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientMixedCosts
open ColdStartV13.VisitCoefficientNativeFieldJets ColdStartV13.VisitCoefficientHSContraction
noncomputable section
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {m d₀ : ℕ}
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "X" => Space d₀
local notation "Y" => ArraySpace m d₀
local notation "K₀" => Fin (Module.finrank ℝ X)

theorem dd_contract (F : W→Op) (hF : ContDiff ℝ 2 F) (P : W→L[ℝ]W) (hP : ‖P‖≤1) (x u : W) :
    (∑ i,∑ j,∑ k,(entry (dd F x u (P (basisDir k))) i j)^2)≤d2s F x u := by
  let b := EuclideanSpace.basisFun I ℝ
  let L := fun i j=>(readEntry i j).comp ((ContinuousLinearMap.apply ℝ Op u).comp (fderiv ℝ (fderiv ℝ F) x))
  have hL (i j : I) (v : W) : L i j v=entry (dd F x u v) i j := by rw [dd_apply F x u v hF];rfl
  have hb (k : I) : b k=basisDir k := EuclideanSpace.basisFun_apply _ _ _
  have hp : ‖P‖^2≤1 := by nlinarith [norm_nonneg P,mul_nonneg (sub_nonneg.mpr hP) (add_nonneg (norm_nonneg P) zero_le_one)]
  have hh (i j : I) : (∑ k,(entry (dd F x u (P (basisDir k))) i j)^2)≤
      ∑ k,(entry (dd F x (basisDir k) u) i j)^2 := by
    have h := insertion_bound (L i j) P b b (stdOrthonormalBasis ℝ ℝ)
    simp only [hb,Real.norm_eq_abs,sq_abs,hL] at h
    apply h.trans
    apply le_trans (mul_le_of_le_one_left (sum_nonneg (fun _ _=>sq_nonneg _)) hp)
    apply sum_le_sum;intro k _
    rw [dd_symmetric F x u (basisDir k) hF]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _=>hh i j))).trans_eq
  unfold d2s
  calc
    _ = ∑ i,∑ k,∑ j,(entry (dd F x (basisDir k) u) i j)^2 := sum_congr rfl (fun _ _=>sum_comm)
    _ = _ := sum_comm

set_option maxHeartbeats 650000 in
theorem two_costs (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) (hperp : (∑ j,e j*h j)=0)
    (T : Y→W) (hT : Differentiable ℝ T) (P : Y→L[ℝ]W) (hP : ‖P‖≤1)
    (F : W→Op) (hF : ContDiff ℝ 2 F) (y : Y)
    (hc : ∀ j : I,fderiv ℝ T y (P.adjoint (basisDir j))=P (P.adjoint (basisDir j)))
    (hh : ∀ v : X,fderiv ℝ T y (lift h v)=P (lift h v)) (L χ : ℝ) :
    let C := cols P.adjoint (EuclideanSpace.basisFun I ℝ)
    let D := cols (lift (d:=d₀) h) (stdOrthonormalBasis ℝ X)
    let H := P.comp (lift h)
    let M := P.comp (lift e)
    let z' := z μ β (normalizedRead β e y)
    let q := Q μ β (normalizedRead β e y)
    (∑ i,(cost C L 1 (first μ β e h T P F i) y+cost D L χ (second μ β e T P F i) y)) ≤
      evaluate F (T y) H M z' q L χ := by
  intro C D H M z' q
  let b := stdOrthonormalBasis ℝ X
  let x := T y
  let f := first μ β e h T P F
  let g := second μ β e T P F
  let u := H z'
  let S := P.comp P.adjoint
  have hn : ‖S‖≤1 := (P.opNorm_comp_le _).trans (by rw [ContinuousLinearMap.adjoint.norm_map];nlinarith [norm_nonneg P,mul_nonneg (sub_nonneg.mpr hP) (add_nonneg (norm_nonneg P) zero_le_one)])
  have hCdir (j : I) : dir C j=P.adjoint (basisDir j) := (cols_dir ..).trans (congrArg P.adjoint (EuclideanSpace.basisFun_apply _ _ _))
  have hDdir (k : K₀) : dir D k=lift h (b k) := cols_dir _ _ _
  have hfx (i j k : I) : (jac (f i) y*C) j k=
      entry (d F x (H (q (M.adjoint (basisDir k))))) i j+entry (dd F x u (S (basisDir k))) i j := by
    rw [restricted_entry,hCdir,first_jet μ hb e h T hT P F hF i j,hc]
    simp only [M,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply];rfl
  have hgx (i : I) (k l : K₀) : (jac (g i) y*D) k l=
      (d F x (H (b l)) (M (q (b k)))) i := by
    rw [restricted_entry,hDdir,second_jet μ hb e h hperp T hT P F (hF.differentiable (by norm_num)) i k y,hh]
    rfl
  have hfc : (∑ i,∑ j,∑ k,((jac (f i) y*C) j k)^2)≤2*(d2s F x u+mixedZ F x H M q) := by
    have ha := dd_contract F hF S hn x u
    have hf' : (∑ i,∑ j,∑ k,((jac (f i) y*C) j k)^2)≤
        ∑ i,∑ j,∑ k,(2*(entry (d F x (H (q (M.adjoint (basisDir k))))) i j)^2+
          2*(entry (dd F x u (S (basisDir k))) i j)^2) := by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      apply sum_le_sum;intro k _
      rw [hfx]
      nlinarith [sq_nonneg (entry (d F x (H (q (M.adjoint (basisDir k))))) i j-entry (dd F x u (S (basisDir k))) i j)]
    simp only [sum_add_distrib,←mul_sum] at hf'
    dsimp only [mixedZ]
    linarith only [ha,hf']
  have hgc : (∑ i,∑ k,∑ l,((jac (g i) y*D) k l)^2)=mixedN F x H M q := by
    simp only [hgx,mixedN];exact sum_comm
  have hval (i j : I) : f i j y=entry (d F x u) i j := rfl
  have hgv (i : I) (k : K₀) : g i k y= F x (M (q (b k))) i := rfl
  have hgval : (∑ i,∑ k,(g i k y)^2)=∑ k : K₀,v0 F x (M (q (b k))) := by simp only [hgv,v0];exact sum_comm
  change (∑ i,(cost C L 1 (f i) y+cost D L χ (g i) y))≤_
  simp only [cost,one_pow,mul_one,sum_add_distrib,←mul_sum,hval,hgval,hgc]
  change L*d1s F x u+_+(L*χ^2*(∑ k : K₀,v0 F x (M (q (b k))))+mixedN F x H M q) ≤
    L*(d1s F x u+χ^2*∑ k : K₀,v0 F x (M (q (b k))))+2*(d2s F x u+mixedZ F x H M q)+mixedN F x H M q
  linarith only [hfc]
end
end ColdStartV13.VisitCoefficientNativeCost
#print axioms ColdStartV13.VisitCoefficientNativeCost.two_costs
