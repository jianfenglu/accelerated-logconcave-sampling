import ColdStartV13.JointPoincare
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Appendix A: logarithmic majorant of the actual split Appell tensor

The tensor split separates all left indices from all right indices.
The Euclidean operator norm of a product is controlled without
turning either group into an entrywise maximum. The true unit-standardized
joint posterior Appell contractions give a bound of one at each positive
bidegree. Finite power-series substitution gives the formal log, and the
positive scalar coefficient is evaluated by weighted Vandermonde. This
proves the factorial split bound in Appendix A's cumulant majorant at the
formal coefficient level, independently for every nontrivial split.
The analytic identification of these coefficients with ordinary iterated
Fréchet derivatives and the subsequent force-path bounds are separate.
-/

namespace ColdStartV13.CumulantMajorant

open MeasureTheory ProbabilityTheory Finset
open ColdStartV13.GaussianSobolev ColdStartV13.AppellCoefficients ColdStartV13.JointPoincare

noncomputable section

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def energy (x : ι → ℝ) : ℝ :=
  ∑ i, (x i)^2

def action (A : ι → κ → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j*x j

def energyBound (A : ι → κ → ℝ) (c : ℝ) : Prop :=
  ∀ y, energy (action A y) ≤ c^2*energy y

def splitBound (A : ι → κ → ℝ) (c : ℝ) : Prop :=
  ∀ x y, |∑ i, x i*action A y i| ≤ c*Real.sqrt (energy x)*Real.sqrt (energy y)

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_reindex {ι₁ : Type*} [Fintype ι₁] (e : ι ≃ ι₁) (x : ι₁ → ℝ) :
    energy (x ∘ e) = energy x :=
  Equiv.sum_comp e (fun j => (x j)^2)

theorem splitBound_of_energyBound {A : ι → κ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : energyBound A c) : splitBound A c := by
  intro x y
  have h := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x (action A y)
  change _ ≤ energy x * energy (action A y) at h
  have h' := (Real.sqrt_le_sqrt h)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (energy_nonneg x)] at h'
  have hA' := Real.sqrt_le_sqrt (hA y)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at hA'
  exact h'.trans ((mul_le_mul_of_nonneg_left hA' (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem energyBound_of_splitBound {A : ι → κ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hA : splitBound A c) : energyBound A c := by
  intro y
  have h := hA (action A y) y
  simp only [← pow_two] at h
  change |energy (action A y)| ≤ _ at h
  rw [abs_of_nonneg (energy_nonneg _)] at h
  let a := Real.sqrt (energy (action A y))
  let b := Real.sqrt (energy y)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hae : a^2 = energy (action A y) := Real.sq_sqrt (energy_nonneg _)
  have hbe : b^2 = energy y := Real.sq_sqrt (energy_nonneg _)
  change energy (action A y) ≤ c*a*b at h
  rw [← hae] at h
  change a^2 ≤ c*a*b at h
  have hs : a ≤ c*b := by
    rcases eq_or_lt_of_le ha with (h0 | hp)
    · rw [← h0]
      exact mul_nonneg hc hb
    · apply le_of_mul_le_mul_left _ hp
      calc
        a*a = a^2 := (pow_two _).symm
        _ ≤ c*a*b := h
        _ = _ := by ring
  rw [← hae, ← hbe]
  exact (pow_le_pow_left₀ ha hs 2).trans_eq (mul_pow _ _ _)

def kron (A : ι → κ → ℝ) (B : ι' → κ' → ℝ) :
    (ι × ι') → (κ × κ') → ℝ :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- Exact tensor-product operator bound, with no dimension factors.
The proof applies the two bounds on separate sides of the product. -/
theorem energyBound_kron {A : ι → κ → ℝ} {B : ι' → κ' → ℝ} {a b : ℝ}
    (hA : energyBound A a) (hB : energyBound B b) :
    energyBound (kron A B) (a*b) := by
  intro x
  let Y (i : ι) (j' : κ') := action A (fun j => x (j,j')) i
  have hx (i : ι) (i' : ι') : action (kron A B) x (i,i') = action B (Y i) i' := by
    unfold action kron Y
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply sum_congr rfl
    intro j' _
    unfold action
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h₁ : energy (action (kron A B) x) ≤ b^2 * ∑ i, energy (Y i) := by
    unfold energy
    rw [Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum
    intro i _
    simp_rw [hx]
    exact hB (Y i)
  have h₂ : (∑ i, energy (Y i)) ≤ a^2 * energy x := by
    change (∑ i, ∑ j', (Y i j')^2) ≤ _
    unfold energy
    rw [Finset.sum_comm,Fintype.sum_prod_type_right,mul_sum]
    exact sum_le_sum fun j' _ => hA (fun j => x (j,j'))
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by rw [mul_pow]; ring))

theorem splitBound_kron {A : ι → κ → ℝ} {B : ι' → κ' → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : splitBound A a) (hB : splitBound B b) :
    splitBound (kron A B) (a*b) :=
  splitBound_of_energyBound (mul_nonneg ha hb)
    (energyBound_kron (energyBound_of_splitBound ha hA) (energyBound_of_splitBound hb hB))

/-- Independently relabeling the left and right index spaces is an
isometry of the split estimate, even for large index products. -/
theorem splitBound_reindex {A : ι → κ → ℝ} {c : ℝ} (hA : splitBound A c)
    (e : ι' ≃ ι) (f : κ' ≃ κ) :
    splitBound (fun i j => A (e i) (f j)) c := by
  intro x y
  have he (i : ι') : action (fun i j => A (e i) (f j)) y i = action A (y ∘ f.symm) (e i) := by
    unfold action
    refine Fintype.sum_equiv f _ _ (fun _ => ?_)
    simp
  have hc : (∑ i, x i*action (fun i j => A (e i) (f j)) y i) =
      ∑ i : ι, (x ∘ e.symm) i*action A (y ∘ f.symm) i := by
    simp only [he]
    exact Fintype.sum_equiv e _ _ (fun _ => by simp)
  rw [hc]
  have h := hA (x ∘ e.symm) (y ∘ f.symm)
  rwa [energy_reindex,energy_reindex] at h

/-- A finite convex combination of tensors with the same split
bound stays within it. This is used for symmetrization on the two
groups after their slots have been concatenated. -/
theorem splitBound_convexSum {α : Type*} [Fintype α]
    (F : α → ι → κ → ℝ) (w : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hm : ∑ j, w j = 1) {c : ℝ} (hF : ∀ j, splitBound (F j) c) :
    splitBound (fun i k => ∑ j, w j * F j i k) c := by
  intro x y
  let b (j : α) : ℝ := ∑ i, x i*action (F j) y i
  have h (i : ι) :
      action (fun i k => ∑ j, w j * F j i k) y i = ∑ j, w j * action (F j) y i := by
    unfold action
    simp_rw [sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← mul_sum]
  have he : (∑ i, x i*action (fun i k => ∑ j, w j*F j i k) y i) = ∑ j, w j*b j := by
    simp_rw [h,mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    unfold b
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  calc
    _ ≤ ∑ j, |w j*b j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, w j*(c*Real.sqrt (energy x)*Real.sqrt (energy y)) := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (hF j x y) (hw j)
    _ = _ := by rw [← sum_mul,hm,one_mul]

/-- Scalar logarithm majorant of Appendix A. The summand is the
contribution of k+1 positive blocks in both groups, divided by k+1.
The coefficient equals that of -log(1-x-y) in the mixed bidegree
(p+1,q+1), with no unaccounted factorial. -/
theorem log_majorant_coefficient (p q : ℕ) :
    (∑ k ∈ Finset.range (p+1), (p.choose k : ℝ)*(q.choose k : ℝ)/(k+1)) =
      ((p+q+1).factorial : ℝ) / ((p+1).factorial * ((q+1).factorial : ℝ)) := by
  have hp : (0:ℝ) < (p+1:ℕ) := by positivity
  have hc (k : ℕ) :
      (p+1:ℝ)*(p.choose k : ℝ) = ((p+1).choose (k+1) : ℝ)*(k+1) := by
    have hh : (p+1)*(p.choose k) = ((p+1).choose (k+1))*(k+1) := by
      rw [Nat.mul_comm, Nat.choose_mul_succ_eq, Nat.choose_succ_right_eq]
    exact_mod_cast hh
  have hV := Nat.add_choose_eq q (p+1) p
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hV
  have hv : (∑ k ∈ Finset.range (p+1), (q.choose k : ℝ)*((p+1).choose (p-k) : ℝ)) =
      ((q+(p+1)).choose p : ℝ) := by exact_mod_cast hV.symm
  have hh : (p+1:ℝ)*(∑ k ∈ Finset.range (p+1), (p.choose k : ℝ)*(q.choose k : ℝ)/(k+1)) =
      ((q+(p+1)).choose p : ℝ) := by
    rw [mul_sum, ← hv]
    apply sum_congr rfl
    intro k hk
    have hk' : k≤p := Finset.mem_range_succ_iff.mp hk
    have hs : (p+1).choose (p-k) = (p+1).choose (k+1) := by
      rw [show p-k=p+1-(k+1) by omega,Nat.choose_symm (by omega)]
    rw [hs, ← mul_div_assoc, ← mul_assoc, hc]
    field_simp
  apply (mul_left_cancel₀ hp.ne')
  push_cast
  rw [hh]
  have hF :
      ((q+(p+1)).choose p : ℝ) * ((q+1).factorial : ℝ) * (p.factorial : ℝ) =
        ((p+q+1).factorial : ℝ) := by
    have he := Nat.choose_mul_factorial_mul_factorial (n := q+(p+1)) (k := p) (by omega)
    rw [show q+(p+1)-p=q+1 by omega,show q+(p+1)=p+q+1 by omega] at he
    have hsum : q+(p+1)=p+q+1 := by omega
    rw [hsum]
    exact_mod_cast (by simpa only [mul_right_comm] using he :
      (p+q+1).choose p * (q+1).factorial * p.factorial = (p+q+1).factorial)
  have hpF : ((p+1).factorial : ℝ) = (p+1:ℝ)*(p.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [hpF, ← hF]
  field_simp

section Actual

variable [DecidableEq ι]

/-- All left and right multi-index coefficients of the actual
two-block normalized mixed Appell moment series. -/
def mixedAppellSeries (q : Measure (V ι)) : MvPowerSeries ι (MvPowerSeries ι ℝ) :=
  fun α β => ∫ z, appell q α z*appell q β z ∂q

omit [DecidableEq ι] in
private theorem coeff_mixedAppellSeries (q : Measure (V ι)) (α β : E ι) :
    MvPowerSeries.coeff β (MvPowerSeries.coeff α (mixedAppellSeries q)) =
      ∫ z, appell q α z*appell q β z ∂q := rfl

/-- There are no pure-degree terms: left degree zero leaves exactly
one in the right block. -/
theorem mixedAppellSeries_left_const (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) : MvPowerSeries.constantCoeff (mixedAppellSeries q) = 1 := by
  ext β
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_mixedAppellSeries]
  simp_rw [appell_zero q,one_mul]
  rw [integral_appell q hq,MvPowerSeries.coeff_one]

/-- Right degree zero also leaves exactly one in the left block.
These are the exact algebraic boundaries for the logarithm. -/
theorem mixedAppellSeries_right_const (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) :
    MvPowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries ι ℝ →+* ℝ)
      (mixedAppellSeries q) = 1 := by
  ext α
  rw [MvPowerSeries.coeff_map,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_mixedAppellSeries]
  simp_rw [appell_zero q,mul_one]
  rw [integral_appell q hq,MvPowerSeries.coeff_one]

def wordWeight (n : ℕ) (ix : Fin n → ι) : ℝ :=
  multiFactorial (wordIndex n ix)/(n.factorial : ℝ)

private def basisAppellPoly (q : Measure (V ι)) (n : ℕ) (ix : Fin n → ι) : P ι :=
  MvPolynomial.C (wordWeight n ix) *
    MvPowerSeries.coeff (wordIndex n ix) (normalizedSeries q)

omit [DecidableEq ι] in
private theorem basisAppellPoly_eval (q : Measure (V ι)) (n : ℕ) (ix : Fin n → ι)
    (z : V ι) : eval (basisAppellPoly q n ix) z =
    wordWeight n ix * appell q (wordIndex n ix) z := by
  simp [basisAppellPoly,eval,appell]

/-- The exact normalized tensor of the homogeneous mixed Appell
coefficient, represented as a matrix on the two ordered index spaces. -/
def appMoment (q : Measure (V ι)) (m n : ℕ) (ix : Fin m → ι) (jx : Fin n → ι) : ℝ :=
  ∫ z, eval (basisAppellPoly q m ix) z*eval (basisAppellPoly q n jx) z ∂q

omit [DecidableEq ι] in
theorem appMoment_eq_coefficient (q : Measure (V ι)) (m n : ℕ)
    (ix : Fin m → ι) (jx : Fin n → ι) :
    appMoment q m n ix jx = wordWeight m ix*wordWeight n jx*
      MvPowerSeries.coeff (wordIndex n jx)
        (MvPowerSeries.coeff (wordIndex m ix) (mixedAppellSeries q)) := by
  unfold appMoment
  rw [coeff_mixedAppellSeries,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change eval (basisAppellPoly q m ix) z*eval (basisAppellPoly q n jx) z =
      wordWeight m ix*wordWeight n jx*(appell q (wordIndex m ix) z*appell q (wordIndex n jx) z)
    rw [basisAppellPoly_eval,basisAppellPoly_eval]
    ring

omit [DecidableEq ι] in
private theorem contract_finite_expand (q : Measure (V ι)) (n : ℕ) (T : (Fin n → ι) → ℝ)
    (z : V ι) : contract q n T z = ∑ j, T j*eval (basisAppellPoly q n j) z := by
  simp only [contract,contractPoly,eval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,
    MvPolynomial.eval_C, basisAppellPoly,wordWeight]
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] in
/-- Exact finite linearity of the actual mixed Appell coefficient
under arbitrary two-group tensor tests. Coefficient integrations
are justified by the actual polynomial moment domain. -/
theorem appMoment_pair_eq (q : Measure (V ι)) (hq : PolynomialMoments q) (m n : ℕ)
    (T : (Fin m → ι) → ℝ) (S : (Fin n → ι) → ℝ) :
    (∑ ix, T ix*action (appMoment q m n) S ix) =
      ∫ z, contract q m T z*contract q n S z ∂q := by
  simp_rw [contract_finite_expand]
  simp only [action]
  let G (i : Fin m → ι) (j : Fin n → ι) (z : V ι) :=
    T i*eval (basisAppellPoly q m i) z*(S j*eval (basisAppellPoly q n j) z)
  have hG (i : Fin m → ι) (j : Fin n → ι) : Integrable (G i j) q := by
    have he : G i j =
        eval ((MvPolynomial.C (T i)*basisAppellPoly q m i) *
          (MvPolynomial.C (S j)*basisAppellPoly q n j)) := by
      funext z
      simp [eval,G]
    rw [he]
    exact hq _
  have he : (fun z : V ι => (∑ i, T i*eval (basisAppellPoly q m i) z) *
        (∑ j, S j*eval (basisAppellPoly q n j) z)) = fun z => ∑ i, ∑ j, G i j z := by
    funext z
    simp only [G,sum_mul,mul_sum]
    exact Finset.sum_comm
  rw [he, integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hG i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hG i j),mul_sum]
  apply sum_congr rfl
  intro j _
  unfold appMoment
  simp_rw [← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by unfold G; ring

end Actual

section Bidegree

variable [DecidableEq ι]

/-- The homogeneous polynomial encoded by any split tensor.
Repeated coordinate indices are collected as actual monomials. -/
def tensorPoly (m n : ℕ) (A : (Fin m → ι) → (Fin n → ι) → ℝ) : P (Sum ι ι) :=
  ∑ ix, ∑ jx, MvPolynomial.monomial
    (Finsupp.mapDomain Sum.inl (wordIndex m ix) + Finsupp.mapDomain Sum.inr (wordIndex n jx))
    (A ix jx)

private def splitWordEquiv (m n : ℕ) :
    (Fin (m+n) → ι) ≃ (Fin m → ι) × (Fin n → ι) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl ι)).trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) ι)

omit [Fintype ι] [DecidableEq ι] in
private theorem wordIndex_split (m n : ℕ) (ix : Fin (m+n) → ι) :
    wordIndex (m+n) ix = wordIndex m ((splitWordEquiv m n) ix).1 +
      wordIndex n ((splitWordEquiv m n) ix).2 := by
  simp only [wordIndex_eq_sum]
  rw [Fin.sum_univ_add]
  rfl

private def concatProduct {m n a b : ℕ}
    (A : (Fin m → ι) → (Fin n → ι) → ℝ)
    (B : (Fin a → ι) → (Fin b → ι) → ℝ) :
    (Fin (m+a) → ι) → (Fin (n+b) → ι) → ℝ :=
  fun i j => kron A B (splitWordEquiv m a i) (splitWordEquiv n b j)

omit [DecidableEq ι] in
private theorem tensorPoly_concat {m n a b : ℕ}
    (A : (Fin m → ι) → (Fin n → ι) → ℝ)
    (B : (Fin a → ι) → (Fin b → ι) → ℝ) :
    tensorPoly (m+a) (n+b) (concatProduct A B) =
      tensorPoly m n A*tensorPoly a b B := by
  classical
  let I (ix : Fin m → ι) (jx : Fin n → ι) : E (Sum ι ι) :=
    Finsupp.mapDomain Sum.inl (wordIndex m ix)+Finsupp.mapDomain Sum.inr (wordIndex n jx)
  let J (ix : Fin a → ι) (jx : Fin b → ι) : E (Sum ι ι) :=
    Finsupp.mapDomain Sum.inl (wordIndex a ix)+Finsupp.mapDomain Sum.inr (wordIndex b jx)
  unfold tensorPoly
  calc
    _ = ∑ l : (Fin m → ι) × (Fin a → ι), ∑ r : (Fin n → ι) × (Fin b → ι),
          MvPolynomial.monomial (I l.1 r.1+J l.2 r.2) (A l.1 r.1*B l.2 r.2) := by
      apply Fintype.sum_equiv (splitWordEquiv m a)
      intro i
      apply Fintype.sum_equiv (splitWordEquiv n b)
      intro j
      simp only [concatProduct,kron,wordIndex_split,Finsupp.mapDomain_add,I,J]
      congr 1
      abel
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      change (∑ i, ∑ i', ∑ j, ∑ j', MvPolynomial.monomial (I i j+J i' j') (A i j*B i' j')) =
        (∑ i, ∑ j, MvPolynomial.monomial (I i j) (A i j))*
          ∑ i', ∑ j', MvPolynomial.monomial (J i' j') (B i' j')
      simp_rw [sum_mul,mul_sum,MvPolynomial.monomial_mul_monomial]
      apply sum_congr rfl
      intro i _
      exact Finset.sum_comm

/-- A split-tensor bound for a homogeneous polynomial at a designated
bidegree. It is witnessed by actual finite coefficients, not just
evaluation along rank-one directions. -/
def Represented (m n : ℕ) (f : P (Sum ι ι)) (c : ℝ) : Prop :=
  ∃ A : (Fin m → ι) → (Fin n → ι) → ℝ, tensorPoly m n A = f ∧ splitBound A c

omit [DecidableEq ι] in
theorem represented_mul {m n a b : ℕ} {f g : P (Sum ι ι)} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hF : Represented m n f c) (hG : Represented a b g d) :
    Represented (m+a) (n+b) (f*g) (c*d) := by
  obtain ⟨A,hA,ha⟩ := hF
  obtain ⟨B,hB,hb⟩ := hG
  exact ⟨concatProduct A B, by rw [tensorPoly_concat,hA,hB],
    splitBound_reindex (splitBound_kron hc hd ha hb) (splitWordEquiv m a) (splitWordEquiv n b)⟩

omit [DecidableEq ι] in
private theorem tensorPoly_add (m n : ℕ)
    (A B : (Fin m → ι) → (Fin n → ι) → ℝ) :
    tensorPoly m n (fun i j => A i j+B i j) = tensorPoly m n A+tensorPoly m n B := by
  simp only [tensorPoly, map_add, sum_add_distrib]

omit [DecidableEq ι] in
private theorem tensorPoly_smul (m n : ℕ) (c : ℝ)
    (A : (Fin m → ι) → (Fin n → ι) → ℝ) :
    tensorPoly m n (fun i j => c*A i j) = c • tensorPoly m n A := by
  simp only [tensorPoly,Finset.smul_sum,MvPolynomial.smul_monomial,smul_eq_mul]

omit [DecidableEq ι] in
theorem represented_zero (m n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Represented m n (0 : P (Sum ι ι)) c := by
  refine ⟨fun _ _ => 0,by simp [tensorPoly],?_⟩
  intro x y
  simp only [action,zero_mul,sum_const_zero,mul_zero,abs_zero]
  positivity

omit [DecidableEq ι] in
theorem represented_add {m n : ℕ} {f g : P (Sum ι ι)} {c d : ℝ}
    (hF : Represented m n f c) (hG : Represented m n g d) :
    Represented m n (f+g) (c+d) := by
  obtain ⟨A,hA,ha⟩ := hF
  obtain ⟨B,hB,hb⟩ := hG
  refine ⟨fun i j => A i j+B i j,by rw [tensorPoly_add,hA,hB],?_⟩
  intro x y
  simp only [action,add_mul,sum_add_distrib,mul_add]
  exact (abs_add_le _ _).trans ((add_le_add (ha x y) (hb x y)).trans_eq (by ring))

omit [DecidableEq ι] in
theorem represented_smul {m n : ℕ} {f : P (Sum ι ι)} {c : ℝ}
    (hF : Represented m n f c) (a : ℝ) :
    Represented m n (a • f) (|a| * c) := by
  obtain ⟨A,hA,ha⟩ := hF
  refine ⟨fun i j => a*A i j,by rw [tensorPoly_smul,hA],?_⟩
  intro x y
  have h (i) : action (fun i j => a*A i j) y i = a*action A y i := by simp [action,mul_assoc,mul_sum]
  simp_rw [h,mul_left_comm (x _) a,← mul_sum,abs_mul]
  exact (mul_le_mul_of_nonneg_left (ha x y) (abs_nonneg _)).trans_eq (by ring)

omit [DecidableEq ι] in
theorem represented_sum {α : Type*} (s : Finset α) (m n : ℕ)
    (f : α → P (Sum ι ι)) (b : α → ℝ)
    (h : ∀ i ∈ s, Represented m n (f i) (b i)) :
    Represented m n (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simpa only [sum_empty] using represented_zero (ι := ι) m n 0 le_rfl
  | cons a s hs ih =>
    simp only [sum_cons]
    exact represented_add (h a (mem_cons_self a s)) (ih fun i hi => h i (mem_cons_of_mem hi))

end Bidegree

section LogPowers

variable [DecidableEq ι]

abbrev BiSeries (R : Type*) := PowerSeries (PowerSeries R)

def bicoeff {R : Type*} [Semiring R] (F : BiSeries R) (m n : ℕ) : R :=
  PowerSeries.coeff n (PowerSeries.coeff m F)

private theorem bicoeff_mul {R : Type*} [Semiring R] (F G : BiSeries R) (m n : ℕ) :
    bicoeff (F*G) m n =
      ∑ i ∈ antidiagonal m, ∑ j ∈ antidiagonal n,
        bicoeff F i.1 j.1*bicoeff G i.2 j.2 := by
  unfold bicoeff
  rw [PowerSeries.coeff_mul, map_sum]
  simp_rw [PowerSeries.coeff_mul]

/-- Coefficientwise split majorization by a nonnegative scalar
series in the two total degrees. -/
structure Dominated (F : BiSeries (P (Sum ι ι))) (G : BiSeries ℝ) : Prop where
  nonnegative : ∀ m n, 0 ≤ bicoeff G m n
  represented : ∀ m n, Represented m n (bicoeff F m n) (bicoeff G m n)

omit [DecidableEq ι] in
/-- The polynomial and degree-counting series multiply together.
Every tensor term uses the exact concatenation product, so the
bound survives without taking an entrywise norm. -/
theorem Dominated.mul {F F' : BiSeries (P (Sum ι ι))} {G G' : BiSeries ℝ}
    (hF : Dominated F G) (hF' : Dominated F' G') : Dominated (F*F') (G*G') := by
  constructor
  · intro m n
    rw [bicoeff_mul]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hF.nonnegative _ _) (hF'.nonnegative _ _)
  · intro m n
    rw [bicoeff_mul,bicoeff_mul]
    apply represented_sum
    intro i hi
    apply represented_sum
    intro j hj
    have hm : i.1+i.2=m := mem_antidiagonal.mp hi
    have hn : j.1+j.2=n := mem_antidiagonal.mp hj
    rw [← hm,← hn]
    exact represented_mul (hF.nonnegative _ _) (hF'.nonnegative _ _)
      (hF.represented _ _) (hF'.represented _ _)

omit [DecidableEq ι] in
theorem Dominated.pow_succ {F : BiSeries (P (Sum ι ι))} {G : BiSeries ℝ}
    (hF : Dominated F G) (k : ℕ) : Dominated (F^(k+1)) (G^(k+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using hF
  | succ k ih => rw [_root_.pow_succ F (k+1),_root_.pow_succ G (k+1)]; exact ih.mul hF

/-- Positive-degree geometrical series in each variable, the
majorant x y / ((1-x)(1-y)) appearing in Appendix A. -/
def scalarMixed : BiSeries ℝ :=
  let h := PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val
  PowerSeries.C h * h.map PowerSeries.C

private theorem scalarMixed_bicoeff_pow (k m n : ℕ) :
    bicoeff (scalarMixed^k) m n =
      (if k ≤ m then (Nat.choose (m-1) (k-1) : ℝ) else 0) *
        (if k ≤ n then (Nat.choose (n-1) (k-1) : ℝ) else 0) ∨ k=0 := by
  by_cases hk : k=0
  · exact Or.inr hk
  · left
    let h : PowerSeries ℝ := PowerSeries.X * (PowerSeries.invOneSubPow ℝ 1).val
    have hpow : h^k = PowerSeries.X^k * (PowerSeries.invOneSubPow ℝ k).val := by
      unfold h
      rw [mul_pow]
      congr 1
      rw [← Units.val_pow_eq_pow_val]
      congr 1
      rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow,PowerSeries.invOneSubPow_eq_inv_one_sub_pow,pow_one]
    have hcoef (u : ℕ) : PowerSeries.coeff u (h^k) =
        if k ≤ u then (Nat.choose (u-1) (k-1) : ℝ) else 0 := by
      rw [hpow,PowerSeries.coeff_X_pow_mul']
      split
      · rename_i hu
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk]
        have he : j+(u-(j+1))=u-1 := by omega
        simp [he]
      · rfl
    change bicoeff ((PowerSeries.C h * h.map PowerSeries.C)^k) m n = _
    unfold bicoeff
    rw [mul_pow,← map_pow,← map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,
      PowerSeries.coeff_mul_C,hcoef,hcoef]
    ring

/-- The exact positive mixed terms of the Appell polynomial generating
series (the full normalized series is one plus this series). -/
def mixedPolynomialSeries (q : Measure (V ι)) : BiSeries (P (Sum ι ι)) :=
  PowerSeries.mk fun m => PowerSeries.mk fun n =>
    if m=0 ∨ n=0 then 0 else tensorPoly m n (appMoment q m n)

omit [DecidableEq ι] in
private theorem bicoeff_mixedPolynomialSeries (q : Measure (V ι)) (m n : ℕ) :
    bicoeff (mixedPolynomialSeries q) m n =
      if m=0 ∨ n=0 then 0 else tensorPoly m n (appMoment q m n) := by
  simp only [bicoeff,mixedPolynomialSeries,PowerSeries.coeff_mk]

private theorem actual_appMoment_splitBound (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    splitBound (appMoment (jointLaw (GibbsCurvature.gibbs F) r y F a) m n) 1 := by
  intro T S
  let : IsProbabilityMeasure (GibbsCurvature.gibbs F) := GibbsCurvature.gibbs_probability hZ
  have hq := jointLaw_polynomialMoments (GibbsCurvature.gibbs F) hr y F a hF hL
  rw [appMoment_pair_eq _ hq]
  simpa only [one_mul,energy] using jointLaw_appell_split_energy F ha hF hcv hL hZ hr y m n T S

/-- The actual normalized mixed coefficients are dominated by
unit coefficients at the positive bidegrees. -/
theorem actual_mixedPolynomial_dominated (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) :
    Dominated (mixedPolynomialSeries (jointLaw (GibbsCurvature.gibbs F) r y F a))
      scalarMixed := by
  have hc (m n : ℕ) : bicoeff scalarMixed m n = if m=0 ∨ n=0 then 0 else 1 := by
    have h := (scalarMixed_bicoeff_pow 1 m n).resolve_right (by omega)
    simp only [pow_one, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at h
    rw [h]
    by_cases hm : m=0
    · simp [hm]
    by_cases hn : n=0
    · simp [hn]
    simp [hm,hn,show 1 ≤ m by omega,show 1 ≤ n by omega]
  constructor
  · intro m n
    rw [hc]
    split <;> norm_num
  · intro m n
    rw [hc,bicoeff_mixedPolynomialSeries]
    split
    · exact represented_zero m n 0 le_rfl
    · exact ⟨_,rfl,actual_appMoment_splitBound F ha hF hcv hL hZ hr y m n⟩

end LogPowers

section LogCoefficient

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem bicoeff_rat_smul (c : ℚ) (f : PowerSeries (P (Sum ι ι))) (n : ℕ) :
    PowerSeries.coeff n ((algebraMap ℚ (PowerSeries (P (Sum ι ι))) c) • f) =
      (c:ℝ) • PowerSeries.coeff n f := by
  rw [smul_eq_mul,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul]
  have h : algebraMap ℚ (P (Sum ι ι)) c = algebraMap ℝ (P (Sum ι ι)) (c:ℝ) := by
    change algebraMap ℚ (P (Sum ι ι)) c = algebraMap ℝ (P (Sum ι ι)) (algebraMap ℚ ℝ c)
    exact (IsScalarTower.algebraMap_apply ℚ ℝ (P (Sum ι ι)) c).symm
  rw [h,Algebra.smul_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem bicoeff_logOf_one_add (F : BiSeries (P (Sum ι ι)))
    (h0 : PowerSeries.constantCoeff F = 0) (m n : ℕ) :
    bicoeff (PowerSeries.logOf (1+F)) (m+1) n =
      ∑ k ∈ Finset.range (m+1), (((-1:ℝ)^k)/(k+1)) • bicoeff (F^(k+1)) (m+1) n := by
  classical
  have he : 1+F-1=F := by abel
  have hs : Function.support (fun k : ℕ => PowerSeries.coeff k
      (PowerSeries.log (PowerSeries (P (Sum ι ι)))) • PowerSeries.coeff (m+1) (F^k)) ⊆
      (Finset.range (m+2) : Set ℕ) := by
    intro k hk
    by_contra h
    apply hk
    have h' : m+1 < k := by
      have hh : ¬k<m+2 := by
        simpa only [Finset.mem_coe,Finset.mem_range] using h
      omega
    have hlt : ((m+1:ℕ) : ENat) < (F^k).order :=
      lt_of_lt_of_le (by exact_mod_cast h') (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k h0)
    have hz := PowerSeries.coeff_of_lt_order (m+1) hlt
    simp [hz]
  unfold bicoeff
  rw [PowerSeries.logOf,he,PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' h0),finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_range_succ',map_add,map_sum]
  have hz : PowerSeries.coeff 0 (PowerSeries.log (PowerSeries (P (Sum ι ι)))) = 0 := by simp
  simp only [hz,zero_smul,map_zero,add_zero]
  apply sum_congr rfl
  intro k _
  rw [PowerSeries.coeff_log,ite_eq_right (by omega),bicoeff_rat_smul]
  push_cast
  rw [pow_succ,pow_succ]
  ring

private theorem scalarMixed_positive_coeff (m n k : ℕ) (hk : k≤m) :
    bicoeff (scalarMixed^(k+1)) (m+1) (n+1) =
      (m.choose k : ℝ)*(n.choose k : ℝ) := by
  have h := (scalarMixed_bicoeff_pow (k+1) (m+1) (n+1)).resolve_right (by omega)
  rcases le_or_gt k n with hn | hn
  · simpa only [Nat.add_sub_cancel_right,ite_eq_left (Nat.succ_le_succ hk),
      ite_eq_left (Nat.succ_le_succ hn)] using h
  · have h₁ : k+1≤m+1 := by omega
    have h₂ : ¬k+1≤n+1 := by omega
    rw [h,ite_eq_left h₁,ite_eq_right h₂,Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,mul_zero,mul_zero]

/-- Source-form formal logarithmic majorization: in bidegree
(m+1,n+1), the actual coefficient has a two-way tensor
representation of split norm at most (m+n+1)!/((m+1)!(n+1)!).
The formal log is evaluated at one plus the genuine mixed Appell
polynomial series, not at an assumed independent marginal. -/
theorem formal_log_Appell_bound
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    let q := jointLaw (GibbsCurvature.gibbs F) r y F a
    let P := mixedPolynomialSeries q
    Represented (m+1) (n+1) (bicoeff (PowerSeries.logOf (1+P)) (m+1) (n+1))
      (((m+n+1).factorial : ℝ) / ((m+1).factorial * ((n+1).factorial : ℝ))) := by
  intro q P
  have hP : Dominated P scalarMixed := actual_mixedPolynomial_dominated F ha hF hcv hL hZ hr y
  have h0 : PowerSeries.constantCoeff P = 0 := by
    apply PowerSeries.ext
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change bicoeff P 0 j = PowerSeries.coeff j 0
    simp [P,bicoeff_mixedPolynomialSeries]
  rw [bicoeff_logOf_one_add P h0, ← log_majorant_coefficient m n]
  apply represented_sum
  intro k hk
  have hkm : k≤m := Finset.mem_range_succ_iff.mp hk
  have hh := (hP.pow_succ k).represented (m+1) (n+1)
  have hSc := represented_smul hh (((-1:ℝ)^k)/(k+1))
  rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ k+1),
    scalarMixed_positive_coeff m n k hkm] at hSc
  convert hSc using 1
  ring

end LogCoefficient

section Symmetry

variable [DecidableEq ι]

/-- Reorder the left derivative slots and the right derivative slots
independently. These permutations act isometrically on word arrays. -/
private def permWord {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Fin m → ι) ≃ (Fin m → ι) :=
  Equiv.arrowCongr σ.symm (Equiv.refl ι)

omit [Fintype ι] [DecidableEq ι] in
private theorem permWord_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m → ι) :
    permWord σ i = i ∘ σ := rfl

def symmetrized (m n : ℕ) (A : (Fin m → ι) → (Fin n → ι) → ℝ) :
    (Fin m → ι) → (Fin n → ι) → ℝ :=
  fun ix jx => ∑ st : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
    ((Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : ℝ)⁻¹) *
      A (ix ∘ st.1) (jx ∘ st.2)

private theorem perm_card_pos (m n : ℕ) :
    0 < (Fintype.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) : ℝ) := by
  exact_mod_cast Fintype.card_pos

omit [DecidableEq ι] in
theorem symmetrized_splitBound {m n : ℕ} {A : (Fin m → ι) → (Fin n → ι) → ℝ} {c : ℝ}
    (hA : splitBound A c) : splitBound (symmetrized m n A) c := by
  apply splitBound_convexSum
  · exact fun _ => inv_nonneg.mpr (perm_card_pos m n).le
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (perm_card_pos m n).ne'
  · intro st
    exact splitBound_reindex hA (permWord st.1) (permWord st.2)

omit [DecidableEq ι] in
/-- Symmetrization over the two independent slot groups leaves the
represented homogeneous polynomial exactly unchanged. -/
theorem tensorPoly_symmetrized (m n : ℕ) (A : (Fin m → ι) → (Fin n → ι) → ℝ) :
    tensorPoly m n (symmetrized m n A) = tensorPoly m n A := by
  classical
  let N := Equiv.Perm (Fin m) × Equiv.Perm (Fin n)
  let w : ℝ := (Fintype.card N : ℝ)⁻¹
  have hperm (st : N) :
      tensorPoly m n (fun i j => A (i ∘ st.1) (j ∘ st.2)) = tensorPoly m n A := by
    unfold tensorPoly
    apply Fintype.sum_equiv (permWord st.1)
    intro i
    apply Fintype.sum_equiv (permWord st.2)
    intro j
    simp only [permWord_apply,wordIndex_permute]
  have he : tensorPoly m n (symmetrized m n A) =
      ∑ st : N, tensorPoly m n (fun i j => w*A (i ∘ st.1) (j ∘ st.2)) := by
    simp only [tensorPoly,symmetrized,map_sum]
    let g (st : N) (i : Fin m → ι) (j : Fin n → ι) : P (Sum ι ι) := MvPolynomial.monomial
      (Finsupp.mapDomain Sum.inl (wordIndex m i)+Finsupp.mapDomain Sum.inr (wordIndex n j))
      (w*A (i ∘ st.1) (j ∘ st.2))
    change (∑ i, ∑ j, ∑ st, g st i j) = ∑ st, ∑ i, ∑ j, g st i j
    calc
      _ = ∑ i, ∑ st, ∑ j, g st i j := sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [he]
  simp only [tensorPoly_smul,hperm,← Finset.sum_smul,sum_const,card_univ,nsmul_eq_mul,w]
  have hN : 0 < (Fintype.card N : ℝ) := perm_card_pos m n
  exact (congrArg (fun t : ℝ => t • tensorPoly m n A)
    (mul_inv_cancel₀ hN.ne')).trans (one_smul _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem symmetrized_reorder (m n : ℕ) (A : (Fin m → ι) → (Fin n → ι) → ℝ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (ix : Fin m → ι) (jx : Fin n → ι) :
    symmetrized m n A (ix ∘ σ) (jx ∘ τ) = symmetrized m n A ix jx := by
  unfold symmetrized
  let e : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin m) × Equiv.Perm (Fin n) :=
    Equiv.prodCongr (Equiv.mulLeft σ) (Equiv.mulLeft τ)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Factorial-scaled, independently symmetric formal cumulant tensor,
with the split operator bound in Appendix A, `oa:lem:appell-cumulants`,
for the genuine posterior's unit-standardized joint law. This is a
formal coefficient assertion, not an analytic Fréchet identification. -/
theorem formal_cumulant_symmetric_split_bound
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    let q := jointLaw (GibbsCurvature.gibbs F) r y F a
    let P := mixedPolynomialSeries q
    ∃ A : (Fin (m+1) → Sum ι ι) → (Fin (n+1) → Sum ι ι) → ℝ,
      tensorPoly (m+1) (n+1) A =
        (((m+1).factorial : ℝ)*((n+1).factorial : ℝ)) •
          bicoeff (PowerSeries.logOf (1+P)) (m+1) (n+1) ∧
      splitBound A ((m+n+1).factorial : ℝ) ∧
      ∀ (σ : Equiv.Perm (Fin (m+1))) (τ : Equiv.Perm (Fin (n+1))) i j,
        A (i ∘ σ) (j ∘ τ) = A i j := by
  intro q P
  let c : ℝ := ((m+1).factorial : ℝ)*((n+1).factorial : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have h := represented_smul (formal_log_Appell_bound F ha hF hcv hL hZ hr y m n) c
  have hcancel : |c| * ((m+n+1).factorial / c) = ((m+n+1).factorial : ℝ) := by
    rw [abs_of_pos hc]
    field_simp
  change Represented (m+1) (n+1) (c • bicoeff (PowerSeries.logOf (1+P)) (m+1) (n+1))
    (|c| * ((m+n+1).factorial / c)) at h
  rw [hcancel] at h
  obtain ⟨A, hpoly, hsplit⟩ := h
  exact ⟨symmetrized (m+1) (n+1) A, (tensorPoly_symmetrized _ _ A).trans hpoly,
    symmetrized_splitBound hsplit, fun σ τ i j => symmetrized_reorder _ _ A σ τ i j⟩

end Symmetry

section SourceIdentity

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_word_monomial {κ : Type*} [Fintype κ]
    (f : ι → κ) (n : ℕ) (i : Fin n → ι) (z : V κ) :
    eval (MvPolynomial.monomial (Finsupp.mapDomain f (wordIndex n i)) (1:ℝ)) z =
      ∏ j, z (f (i j)) := by
  have he : Finsupp.mapDomain f (wordIndex n i) = ∑ j, Finsupp.single (f (i j)) 1 := by
    rw [wordIndex_eq_sum]
    change Finsupp.mapDomain.addMonoidHom f (∑ j, Finsupp.single (i j) 1) = _
    rw [map_sum]
    exact sum_congr rfl fun _ _ => Finsupp.mapDomain_single
  rw [he,MvPolynomial.monomial_sum_one]
  change MvPolynomial.eval (fun k => z k) (∏ j, MvPolynomial.X (f (i j))) = _
  simp only [map_prod,MvPolynomial.eval_X]

omit [DecidableEq ι] in
/-- The polynomial defined from the true mixed Appell tensor has the
exact source evaluation on both slots: on a pair of directions it
is the moment of their two homogeneous normalized series
contractions. -/
theorem appMoment_poly_eval (q : Measure (V ι)) (hq : PolynomialMoments q)
    (m n : ℕ) (z : V (Sum ι ι)) :
    eval (tensorPoly m n (appMoment q m n)) z =
      ∫ x, contract q m (fun i => ∏ j, z (.inl (i j))) x *
        contract q n (fun i => ∏ j, z (.inr (i j))) x ∂q := by
  rw [← appMoment_pair_eq q hq]
  unfold tensorPoly action
  have he (i : Fin m → ι) (j : Fin n → ι) :
      eval (MvPolynomial.monomial
        (Finsupp.mapDomain Sum.inl (wordIndex m i)+Finsupp.mapDomain Sum.inr (wordIndex n j))
        (appMoment q m n i j)) z =
      (∏ k, z (.inl (i k))) * (appMoment q m n i j * ∏ k, z (.inr (j k))) := by
    let a : E (Sum ι ι) := Finsupp.mapDomain Sum.inl (wordIndex m i)
    let b : E (Sum ι ι) := Finsupp.mapDomain Sum.inr (wordIndex n j)
    change eval (MvPolynomial.monomial (a+b) (appMoment q m n i j)) z = _
    rw [← show MvPolynomial.monomial a (1:ℝ) *
        (MvPolynomial.C (appMoment q m n i j)*MvPolynomial.monomial b (1:ℝ)) =
        MvPolynomial.monomial (a+b) (appMoment q m n i j) by
      rw [MvPolynomial.C_mul_monomial,mul_one,MvPolynomial.monomial_mul_monomial,one_mul]]
    have h₁ := eval_word_monomial (fun j => Sum.inl (β := ι) j) m i z
    have h₂ := eval_word_monomial (fun i => Sum.inr (α := ι) i) n j z
    change (MvPolynomial.eval (fun k => z k)) _ = _
    rw [map_mul,map_mul,MvPolynomial.eval_C]
    change eval (MvPolynomial.monomial a 1) z *
        (appMoment q m n i j * eval (MvPolynomial.monomial b 1) z) = _
    rw [h₁,h₂]
  have hSum (i : Fin m → ι) :
      eval (∑ j : Fin n → ι, MvPolynomial.monomial
        (Finsupp.mapDomain Sum.inl (wordIndex m i)+Finsupp.mapDomain Sum.inr (wordIndex n j))
        (appMoment q m n i j)) z =
        ∑ j : Fin n → ι, (∏ k, z (.inl (i k)))*(appMoment q m n i j*∏ k, z (.inr (j k))) := by
    change (MvPolynomial.eval (fun k => z k)) _ = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => he i j
  change (MvPolynomial.eval (fun k => z k)) _ = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact hSum i

end SourceIdentity

end

end ColdStartV13.CumulantMajorant
