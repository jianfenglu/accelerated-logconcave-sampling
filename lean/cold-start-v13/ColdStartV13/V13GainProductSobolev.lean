import ColdStartV13.V13GainProductCaps
import ColdStartV13.V13HigherGainSobolev

/-!
# First actual `∇δρ` product estimate for `B C/ρ²`

Both ordered Leibniz rules are derived for the genuine product.
The only external dimension in the integral estimate is the
number of free force output coordinates.
-/
namespace ColdStartV13.V13GainProductSobolev

open Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainProductCaps ColdStartV13.V13HigherGainSobolev
open private ColdStartV13.GaussianSobolevGrowth.partial_mul ColdStartV13.GaussianSobolevGrowth.growth_finset_sum from ColdStartV13.GaussianSobolevGrowth

noncomputable section

variable {z m o : Type*} [Fintype z] [DecidableEq z] [Fintype m] [Fintype o]

def D (ρ : ℝ) (k : z) (f : V z→ℝ) : V z→ℝ := fun y=>ρ*partialD k f y

private theorem d_smooth {n : WithTop ENat} {f : V z→ℝ}
    (h : ContDiff ℝ (n+1) f) (ρ : ℝ) (k : z) : ContDiff ℝ n (D ρ k f) := by
  have hh : ContDiff ℝ n (partialD k f) :=
    (h.fderiv_right (m:=n) le_rfl).clm_apply contDiff_const
  exact contDiff_const.mul hh

private theorem d_prod (ρ : ℝ) (k : z) (f g : V z→ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    D ρ k (fun y=>f y*g y) = fun y=>D ρ k f y*g y+f y*D ρ k g y := by
  funext y
  unfold D
  rw [ColdStartV13.GaussianSobolevGrowth.partial_mul (hf.differentiable_one y)
    (hg.differentiable_one y)]
  ring

private theorem d_add (ρ : ℝ) (k : z) (f g : V z→ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    D ρ k (fun y=>f y+g y) = fun y=>D ρ k f y+D ρ k g y := by
  funext y
  unfold D partialD
  change ρ*fderiv ℝ (f+g) y (basisDir k)=_
  rw [fderiv_add (hf.differentiable_one y) (hg.differentiable_one y)]
  simp only [add_apply,mul_add]

private theorem d_sum (ρ : ℝ) (k : z) {I : Type*} [Fintype I] (f : I→V z→ℝ)
    (hf : ∀ i,ContDiff ℝ 1 (f i)) :
    D ρ k (fun y=>∑ i,f i y)=fun y=>∑ i,D ρ k (f i) y := by
  have he : (fun y=>∑ i,f i y)=∑ i,f i := by
    funext y
    simp only [Finset.sum_apply]
  funext y
  unfold D partialD
  rw [he,fderiv_sum (fun i _=>(hf i).differentiable_one y)]
  simp only [_root_.sum_apply,mul_sum]

omit [DecidableEq z] in
private theorem contDiff_rowSum {I : Type*} {n : WithTop ENat}
    (s : Finset I) (f : I→V z→ℝ) (hf : ∀ i∈s,ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y=>∑ i∈s,f i y) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa only [sum_empty] using
      (contDiff_const : ContDiff ℝ n (fun _ : V z=>(0:ℝ)))
  | cons i s hs ih =>
    simp_rw [sum_cons]
    exact (hf i (mem_cons_self i s)).add (ih fun j hj=>hf j (mem_cons_of_mem hj))

/-- Actual operator product of the two coefficient fields. -/
def productField (A : o→m→V z→ℝ) (C : m→z→V z→ℝ) (i : o) (j : z) : V z→ℝ :=
  fun y=>∑ p,A i p y*C p j y

omit [Fintype o] in
theorem product_first_jet (A : o→m→V z→ℝ) (C : m→z→V z→ℝ)
    (hA : ∀ i p,ContDiff ℝ 1 (A i p)) (hC : ∀ p j,ContDiff ℝ 1 (C p j))
    (ρ : ℝ) (i : o) (k j : z) :
    D ρ k (productField A C i j)=fun y=>
      (∑ p,D ρ k (A i p) y*C p j y)+(∑ p,A i p y*D ρ k (C p j) y) := by
  unfold productField
  rw [d_sum ρ k _ (fun p=>(hA i p).mul (hC p j))]
  funext y
  simp_rw [d_prod ρ k _ _ (hA _ _) (hC _ _),sum_add_distrib]

omit [Fintype o] in
theorem product_second_jet (A : o→m→V z→ℝ) (C : m→z→V z→ℝ)
    (hA : ∀ i p,ContDiff ℝ 2 (A i p)) (hC : ∀ p j,ContDiff ℝ 2 (C p j))
    (ρ : ℝ) (i : o) (k l j : z) :
    D ρ l (D ρ k (productField A C i j))=fun y=>
      (∑ p,D ρ l (D ρ k (A i p)) y*C p j y) +
      (∑ p,D ρ k (A i p) y*D ρ l (C p j) y) +
      (∑ p,D ρ l (A i p) y*D ρ k (C p j) y) +
      (∑ p,A i p y*D ρ l (D ρ k (C p j)) y) := by
  have ha (p : m) : ContDiff ℝ 1 (A i p) := (hA i p).of_le (by norm_num)
  have hc (p : m) : ContDiff ℝ 1 (C p j) := (hC p j).of_le (by norm_num)
  have hda (p : m) : ContDiff ℝ 1 (D ρ k (A i p)) := d_smooth (hA i p) ρ k
  have hdc (p : m) : ContDiff ℝ 1 (D ρ k (C p j)) := d_smooth (hC p j) ρ k
  let X := fun y=>∑ p,D ρ k (A i p) y*C p j y
  let Y := fun y=>∑ p,A i p y*D ρ k (C p j) y
  have hX : ContDiff ℝ 1 X := contDiff_rowSum univ _ (fun p _=>(hda p).mul (hc p))
  have hY : ContDiff ℝ 1 Y := contDiff_rowSum univ _ (fun p _=>(ha p).mul (hdc p))
  rw [product_first_jet A C (fun i p=>(hA i p).of_le (by norm_num))
    (fun p j=>(hC p j).of_le (by norm_num))]
  change D ρ l (fun y=>X y+Y y)=_
  rw [d_add ρ l X Y hX hY]
  unfold X Y
  rw [d_sum ρ l _ (fun p=>(hda p).mul (hc p)),d_sum ρ l _ (fun p=>(ha p).mul (hdc p))]
  funext y
  simp_rw [d_prod ρ l (D ρ k (A i _)) (C _ j) (hda _) (hc _),
    d_prod ρ l (A i _) (D ρ k (C _ j)) (ha _) (hdc _),sum_add_distrib]
  ring

set_option maxHeartbeats 1400000 in
/-- First higher parameter-product energy. Put A=B/(ar), and C equal
to the manuscript clock/gain coefficient divided by ρ². Output row
caps for A come from the checked Q spatial jets; the three C split
caps are kept explicit. Gaussian regularity is a separate premise. -/
theorem first_gain_product_sobolev (A : o→m→V z→ℝ) (C : m→z→V z→ℝ)
    (hA : ∀ i p,ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A i p))
    (hC : ∀ p j,ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (C p j))
    {ρ a₀ a₁ a₂ c₀ c₁ c₂ : ℝ} (hρ : ρ^2≤1)
    (hc₀ : 0≤c₀) (hc₁ : 0≤c₁) (hc₂ : 0≤c₂)
    (hA₀ : ∀ i y,energy (fun p=>A i p y)≤a₀^2)
    (hA₁ : ∀ i y,energy (fun q : m×z=>D ρ q.2 (A i q.1) y)≤a₁^2)
    (hA₂ : ∀ i y,energy (fun q : m×(z×z)=>D ρ q.2.2 (D ρ q.2.1 (A i q.1)) y)≤a₂^2)
    (hC₀ : ∀ y,splitBound (fun p j=>C p j y) c₀)
    (hC₁ : ∀ y,splitBound (fun p (q : z×z)=>D ρ q.1 (C p q.2) y) c₁)
    (hC₂ : ∀ y,splitBound (fun p (q : (z×z)×z)=>D ρ q.1.2 (D ρ q.1.1 (C p q.2)) y) c₂)
    (hG₁ : ∀ i j k,GrowthTwo (D ρ k (productField A C i j)))
    (hG₀ : ∀ i p,PolyGrowth (A i p)) (hGc : ∀ p j,PolyGrowth (C p j)) :
    (∑ i,∑ k,∫ y,(D ρ k (fun x=>ρ*divergence (productField A C i) x) y)^2 ∂gaussian z)≤
      2*(Fintype.card o : ℝ)*
        (2*((a₁*c₀)^2+(a₀*c₁)^2)+4*((a₂*c₀)^2+(a₁*c₁)^2+(a₁*c₁)^2+(a₀*c₂)^2)
          +ρ^4*(a₀*c₀)^2) := by
  let U := productField A C
  have hU (i : o) (j : z) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U i j) :=
    contDiff_rowSum univ _ (fun p _=>(hA i p).mul (hC p j))
  have hG (i : o) (j : z) : PolyGrowth (U i j) :=
    ColdStartV13.GaussianSobolevGrowth.growth_finset_sum _ _
      (fun p _ => (hG₀ i p).mul (hGc p j))
  have h0 (i : o) (y : V z) : (∑ j,(U i j y)^2)≤(a₀*c₀)^2 := by
    have h := (contracted_row_energy (fun p=>A i p y) (fun p j=>C p j y) hc₀ (hC₀ y)).trans
      (mul_le_mul_of_nonneg_left (hA₀ i y) (sq_nonneg c₀))
    simpa only [energy,U,productField,mul_pow,mul_comm (a₀^2) (c₀^2)] using h
  have hfirst (i : o) (k j : z) := product_first_jet A C
    (fun i p=>(hA i p).of_le (by simp : (1:WithTop ENat)≤((⊤ : ENat) : WithTop ENat)))
    (fun p j=>(hC p j).of_le (by simp)) ρ i k j
  have hsecond (i : o) (k l j : z) := product_second_jet A C
    (fun i p=>(hA i p).of_le (by simp : (2:WithTop ENat)≤((⊤ : ENat) : WithTop ENat)))
    (fun p j=>(hC p j).of_le (by simp)) ρ i k l j
  have h1 (i : o) (y : V z) :
      (∑ k,∑ j,(D ρ k (U i j) y)^2)≤2*((a₁*c₀)^2+(a₀*c₁)^2) := by
    have hh := first_product_row_energy (fun p=>A i p y)
      (fun q=>D ρ q.2 (A i q.1) y) (fun p j=>C p j y)
      (fun p q=>D ρ q.1 (C p q.2) y) (hA₀ i y) (hA₁ i y) hc₀ hc₁ (hC₀ y) (hC₁ y)
    simpa only [U,hfirst,energy,Fintype.sum_prod_type] using hh
  have h2 (i : o) (y : V z) :
      (∑ k,∑ j,∑ l,(D ρ l (D ρ k (U i j)) y)^2)≤
      4*((a₂*c₀)^2+(a₁*c₁)^2+(a₁*c₁)^2+(a₀*c₂)^2) := by
    have hh := second_product_row_energy (fun p=>A i p y)
      (fun q=>D ρ q.2 (A i q.1) y) (fun q=>D ρ q.2.2 (D ρ q.2.1 (A i q.1)) y)
      (fun p j=>C p j y) (fun p q=>D ρ q.1 (C p q.2) y)
      (fun p q=>D ρ q.1.2 (D ρ q.1.1 (C p q.2)) y)
      (hA₀ i y) (hA₁ i y) (hA₂ i y) hc₀ hc₁ hc₂ (hC₀ y) (hC₁ y) (hC₂ y)
    calc
      _ = ∑ k,∑ l,∑ j,(D ρ l (D ρ k (U i j)) y)^2 := by
        apply sum_congr rfl
        intro k _
        rw [sum_comm]
      _ ≤ _ := by simpa only [U,hsecond,energy,Fintype.sum_prod_type] using hh
  exact first_gain_commutator_energy U hU hρ hG hG₁ h0 h1 h2

/-- Explicit low-order L exponent. The three scheduled spatial
A-row caps are at most L^18 when L≥2; a uniform C split cap L^c
then yields a degree 36+2c upper bound for the first energy. -/
theorem first_gain_product_L_bound (A : o→m→V z→ℝ) (C : m→z→V z→ℝ)
    (hA : ∀ i p,ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A i p))
    (hC : ∀ p j,ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (C p j))
    {ρ L : ℝ} (hρ : ρ^2≤1) (hL : 2≤L) (c : ℕ)
    (hA₀ : ∀ i y,energy (fun p=>A i p y)≤(L^18)^2)
    (hA₁ : ∀ i y,energy (fun q : m×z=>D ρ q.2 (A i q.1) y)≤(L^18)^2)
    (hA₂ : ∀ i y,energy (fun q : m×(z×z)=>D ρ q.2.2 (D ρ q.2.1 (A i q.1)) y)≤(L^18)^2)
    (hC₀ : ∀ y,splitBound (fun p j=>C p j y) (L^c))
    (hC₁ : ∀ y,splitBound (fun p (q : z×z)=>D ρ q.1 (C p q.2) y) (L^c))
    (hC₂ : ∀ y,splitBound (fun p (q : (z×z)×z)=>D ρ q.1.2 (D ρ q.1.1 (C p q.2)) y) (L^c))
    (hG₁ : ∀ i j k,GrowthTwo (D ρ k (productField A C i j)))
    (hG₀ : ∀ i p,PolyGrowth (A i p)) (hGc : ∀ p j,PolyGrowth (C p j)) :
    (∑ i,∑ k,∫ y,(D ρ k (fun x=>ρ*divergence (productField A C i) x) y)^2 ∂gaussian z)≤
      42*(Fintype.card o : ℝ)*L^(2*(18+c)) := by
  have hLc : 0≤L^c := pow_nonneg (by linarith) _
  have hρ4 : ρ^4≤1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_one₀ (sq_nonneg ρ) hρ
  let W := (L^18*L^c)^2
  have hW : 0≤W := sq_nonneg _
  have h := first_gain_product_sobolev A C hA hC hρ hLc hLc hLc
    hA₀ hA₁ hA₂ hC₀ hC₁ hC₂ hG₁ hG₀ hGc
  calc
    _ ≤ 2*(Fintype.card o : ℝ)*(2*(W+W)+4*(W+W+W+W)+ρ^4*W) := h
    _ ≤ 2*(Fintype.card o : ℝ)*(2*(W+W)+4*(W+W+W+W)+W) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hW hρ4) _)
        (by positivity)
    _ = _ := by dsimp [W]; rw [← pow_add,← pow_mul, mul_comm (18+c) 2]; ring

end
end ColdStartV13.V13GainProductSobolev
