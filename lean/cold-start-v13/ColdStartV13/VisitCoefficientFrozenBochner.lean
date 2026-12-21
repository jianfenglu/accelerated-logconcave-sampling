import ColdStartV13.VisitCoefficientNativeLawCost
/-! Restricted-Böchner comparison with the frozen-center representative:
derivatives in unrelated ancestral directions are never priced. -/
namespace ColdStartV13.VisitCoefficientFrozenBochner
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientNativeFieldJets
open ColdStartV13.VisitCoefficientNativeCost ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitCoefficientGlobalBochner ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.VisitCoefficientMixedCosts ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientTwoRows
open ColdStartV13.GainAxisWeightedInverse ColdStartV13.ClockFittedAllSlots ColdStartV13.VisitCoefficientHSContraction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {m d : ℕ}
local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "K₀" => Fin (Module.finrank ℝ X)

theorem diff_line {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g : E→Z} {x v : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : ∀ t : ℝ,f (x+t • v)=g (x+t • v)) : fderiv ℝ f x v=fderiv ℝ g x v := by
  let l := fun t : ℝ=>x+t • v
  have hl : HasDerivAt l v 0 := by simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hh : f ∘ l=g ∘ l := funext he
  have h₁ : HasFDerivAt f (fderiv ℝ f x) (l 0) := by simpa [l] using hf.hasFDerivAt
  have h₂ : HasFDerivAt g (fderiv ℝ g x) (l 0) := by simpa [l] using hg.hasFDerivAt
  have h₁' := h₁.comp_hasDerivAt 0 hl
  rw [hh] at h₁'
  exact h₁'.unique (h₂.comp_hasDerivAt 0 hl)

theorem same_cost {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] (C : Matrix A D ℝ)
    (f g : D→V A→ℝ) (y : V A) (L c : ℝ) (hf : ∀ j,Differentiable ℝ (f j)) (hg : ∀ j,Differentiable ℝ (g j))
    (hfg : ∀ j,f j y=g j y) (hdir : ∀ j k (t : ℝ),f j (y+t • dir C k)=g j (y+t • dir C k)) :
    cost C L c f y=cost C L c g y := by
  have h (j k : D) : (jac f y*C) j k=(jac g y*C) j k := by
    rw [restricted_entry,restricted_entry]
    exact diff_line (hf j y) (hg j y) (hdir j k)
  simp only [cost,hfg,h]

set_option maxHeartbeats 650000 in
theorem frozen_cost {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) (e h : Fin m→ℝ)
    (hperp : (∑ j,e j*h j)=0) (T : Y→W) (hT : ContDiff ℝ 2 T) (P : Y→L[ℝ]W) (hP : ‖P‖≤1)
    (K : W→L[ℝ]A) (hK : ∀ v,K (P v)=0) (F F₀ : W→Op) (hF : ContDiff ℝ 3 F) (hF₀ : ContDiff ℝ 3 F₀)
    (y : Y) (same : ∀ x,K x=K (T y) → F x=F₀ x)
    (hc : ∀ j : I,fderiv ℝ T y (P.adjoint (basisDir j))=P (P.adjoint (basisDir j)))
    (hh : ∀ v : X,fderiv ℝ T y (lift h v)=P (lift h v))
    (freezeC : ∀ j : I,∀ t : ℝ,K (T (y+t • P.adjoint (basisDir j)))=K (T y))
    (freezeD : ∀ k : K₀,∀ t : ℝ,K (T (y+t • lift h (stdOrthonormalBasis ℝ X k)))=K (T y)) (L χ : ℝ) :
    let C := cols P.adjoint (EuclideanSpace.basisFun I ℝ)
    let D := cols (lift (d:=d) h) (stdOrthonormalBasis ℝ X)
    (∑ i,(cost C L 1 (first μ β e h T P F i) y+cost D L χ (second μ β e T P F i) y)) ≤
      evaluate F₀ (T y) (P.comp (lift h)) (P.comp (lift e)) (z μ β (normalizedRead β e y))
        (Q μ β (normalizedRead β e y)) L χ := by
  intro C D
  let f := first μ β e h T P F
  let g := second μ β e T P F
  let f₀ := first μ β e h T P F₀
  let g₀ := second μ β e T P F₀
  have f_eq (v : Y) (hv : K (T v)=K (T y)) (i j : I) : f i j v=f₀ i j v := by
    let u := P (velocity μ β e h v)
    have hd : fderiv ℝ F (T v) u=fderiv ℝ F₀ (T v) u := by
      apply diff_line (hF.differentiable (by norm_num) _) (hF₀.differentiable (by norm_num) _)
      intro t
      apply same
      simp only [map_add,map_smul,u,hK,smul_zero,add_zero,hv]
    exact congrArg (fun a : Op=>entry a i j) hd
  have g_eq (v : Y) (hv : K (T v)=K (T y)) (i : I) (k : K₀) : g i k v=g₀ i k v := by
    unfold g g₀ second
    rw [same _ hv]
  have h1 := fields_C2 μ hb e h T hT P F hF
  have h0 := fields_C2 μ hb e h T hT P F₀ hF₀
  have hCdir (j : I) : dir C j=P.adjoint (basisDir j) := (cols_dir ..).trans (congrArg P.adjoint (EuclideanSpace.basisFun_apply _ _ _))
  have hDdir (k : K₀) : dir D k=lift h (stdOrthonormalBasis ℝ X k) := cols_dir _ _ _
  have cf (i : I) : cost C L 1 (f i) y=cost C L 1 (f₀ i) y := by
    apply same_cost C _ _ y L 1 (fun j=>((h1 i).1 j).differentiable (by norm_num)) (fun j=>((h0 i).1 j).differentiable (by norm_num)) (f_eq y rfl i)
    intro j k t;rw [hCdir];exact f_eq _ (freezeC k t) i j
  have cg (i : I) : cost D L χ (g i) y=cost D L χ (g₀ i) y := by
    apply same_cost D _ _ y L χ (fun k=>((h1 i).2 k).differentiable (by norm_num)) (fun k=>((h0 i).2 k).differentiable (by norm_num)) (g_eq y rfl i)
    intro j k t;rw [hDdir];exact g_eq _ (freezeD k t) i j
  change (∑ i,(cost C L 1 (f i) y+cost D L χ (g i) y))≤_
  simp only [cf,cg]
  exact two_costs μ hb e h hperp T (hT.differentiable (by norm_num)) P hP F₀ (hF₀.of_le (by norm_num)) y hc hh L χ
end
end ColdStartV13.VisitCoefficientFrozenBochner
#print axioms ColdStartV13.VisitCoefficientFrozenBochner.frozen_cost
