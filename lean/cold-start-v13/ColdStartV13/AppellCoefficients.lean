import ColdStartV13.AppellEnergy
import ColdStartV13.PosteriorMixedJets
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Actual normalized exponential Appell coefficients

The coefficients are taken in the formal variables of the exponential
moment-generating series. Their values are polynomial functions of the
position, with the genuine normalized moment denominator. Formal series
are only used coefficientwise: all expectation interchanges are finite.
-/

namespace ColdStartV13.AppellCoefficients

open MeasureTheory ProbabilityTheory Set Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.AppellEnergy
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev P (ι : Type*) := MvPolynomial ι ℝ
abbrev E (ι : Type*) := ι →₀ ℕ

def eval (p : P ι) (z : V ι) : ℝ := MvPolynomial.eval (fun i => z i) p

omit [DecidableEq ι] in
private theorem eval_C_fn (a : ℝ) : eval (MvPolynomial.C a : P ι) = fun _ => a := by
  funext z
  simp [eval]

omit [DecidableEq ι] in
private theorem eval_add_fn (p q : P ι) : eval (p+q) = fun z => eval p z+eval q z := by
  funext z
  simp [eval]

omit [DecidableEq ι] in
private theorem eval_mul_X_fn (p : P ι) (j : ι) : eval (p*MvPolynomial.X j) =
    fun z => eval p z*z j := by
  funext z
  simp [eval]

def multiFactorial (α : E ι) : ℝ := ∏ i, (Nat.factorial (α i) : ℝ)

omit [DecidableEq ι] in
private theorem multiFactorial_pos (α : E ι) : 0 < multiFactorial α := by
  unfold multiFactorial
  exact prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos (α j)

omit [DecidableEq ι] in
private theorem multiFactorial_zero : multiFactorial (0 : E ι) = 1 := by simp [multiFactorial]

private theorem multiFactorial_add_single (α : E ι) (i : ι) :
    multiFactorial (α+Finsupp.single i 1) = (α i+1)*multiFactorial α := by
  classical
  unfold multiFactorial
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  have he (j : ι) (hj : j ∈ (Finset.univ : Finset ι).erase i) :
      (α+Finsupp.single i 1 : E ι) j = α j := by
    simp [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  have he' : (∏ j ∈ (Finset.univ : Finset ι).erase i, (Nat.factorial ((α+Finsupp.single i 1 : E ι) j) : ℝ)) =
      ∏ j ∈ (Finset.univ : Finset ι).erase i, (Nat.factorial (α j) : ℝ) :=
    prod_congr rfl fun j hj => by rw [he j hj]
  rw [he']
  simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, mul_assoc]

/-- Coefficient of the product of ordinary exponential formal series
in the coordinates. The position is a polynomial variable. -/
def expSeries : MvPowerSeries ι (P ι) :=
  fun α => MvPolynomial.monomial α (multiFactorial α)⁻¹

/-- The coefficientwise actual moment-generating denominator. -/
def momentSeries (q : Measure (V ι)) : MvPowerSeries ι ℝ :=
  fun α => ∫ z, eval (MvPowerSeries.coeff α expSeries) z ∂q

/-- The polynomial coefficient series of the normalized exponential. -/
def normalizedSeries (q : Measure (V ι)) : MvPowerSeries ι (P ι) :=
  expSeries * MvPowerSeries.map MvPolynomial.C (momentSeries q)⁻¹

def appell (q : Measure (V ι)) (α : E ι) (z : V ι) : ℝ :=
  eval (MvPowerSeries.coeff α (normalizedSeries q)) z

/-- Each actual polynomial position test is L¹. This is later supplied
by the bona-fide Gaussian-tilted joint law, not assumed as Appell
orthogonality. -/
def PolynomialMoments (q : Measure (V ι)) : Prop :=
  ∀ p : P ι, Integrable (eval p) q

omit [DecidableEq ι] in
private theorem coeff_expSeries (α : E ι) :
    MvPowerSeries.coeff α (expSeries : MvPowerSeries ι (P ι)) =
      MvPolynomial.monomial α (multiFactorial α)⁻¹ := rfl

omit [DecidableEq ι] in
private theorem coeff_momentSeries (q : Measure (V ι)) (α : E ι) :
    MvPowerSeries.coeff α (momentSeries q) =
      ∫ z, eval (MvPowerSeries.coeff α expSeries) z ∂q := rfl

omit [DecidableEq ι] in
private theorem constantCoeff_momentSeries (q : Measure (V ι)) [IsProbabilityMeasure q] :
    MvPowerSeries.constantCoeff (momentSeries q) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_momentSeries, coeff_expSeries,
    multiFactorial_zero, inv_one, MvPolynomial.monomial_zero']
  simp [eval]

/-- Normalization before taking derivatives: for the genuine law, the
only normalized exponential coefficient with nonzero mean is α=0. -/
theorem integral_appell (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (α : E ι) :
    (∫ z, appell q α z ∂q) = if α=0 then 1 else 0 := by
  unfold appell normalizedSeries
  rw [MvPowerSeries.coeff_mul]
  simp only [eval, map_sum, map_mul, MvPowerSeries.coeff_map, MvPolynomial.eval_C]
  rw [integral_finsetSum _]
  · simp only [integral_mul_const]
    change (∑ x ∈ antidiagonal α,
      MvPowerSeries.coeff x.1 (momentSeries q)*MvPowerSeries.coeff x.2 (momentSeries q)⁻¹) = _
    rw [← MvPowerSeries.coeff_mul, MvPowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_momentSeries]; exact one_ne_zero), MvPowerSeries.coeff_one]
  · intro a _
    exact (hq (MvPowerSeries.coeff a.1 expSeries)).mul_const _

omit [DecidableEq ι] in
/-- The constant coefficient actually is the polynomial one,
pointwise rather than just in expectation. -/
theorem appell_zero (q : Measure (V ι)) [IsProbabilityMeasure q] (z : V ι) :
    appell q 0 z = 1 := by
  have hn : MvPowerSeries.coeff 0 (expSeries : MvPowerSeries ι (P ι)) = 1 := by
    rw [coeff_expSeries, multiFactorial_zero, inv_one, MvPolynomial.monomial_zero', map_one]
  have hm : MvPowerSeries.coeff 0 ((momentSeries q)⁻¹) = 1 := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_inv,
      constantCoeff_momentSeries, inv_one]
  unfold appell normalizedSeries
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hn,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, hm, map_one, mul_one]
  simp [eval]

private theorem coeffwise_pderiv_exp (α : E ι) (i : ι) :
    MvPolynomial.pderiv i (MvPowerSeries.coeff α (expSeries : MvPowerSeries ι (P ι))) =
      MvPowerSeries.coeff α (MvPowerSeries.monomial (Finsupp.single i 1) 1 * expSeries) := by
  rw [MvPowerSeries.coeff_monomial_mul, coeff_expSeries, MvPolynomial.pderiv_monomial]
  by_cases h : Finsupp.single i 1 ≤ α
  · rw [ite_eq_left h, one_mul, coeff_expSeries]
    have he := tsub_add_cancel_of_le h
    have hh := multiFactorial_add_single (α-Finsupp.single i 1 : E ι) i
    rw [he] at hh
    have hcount : α i = (α-Finsupp.single i 1 : E ι) i + 1 := by
      have h := congrFun (congrArg DFunLike.coe he) i
      simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] using h.symm
    have hc : (α i : ℝ) = ((α-Finsupp.single i 1 : E ι) i : ℝ)+1 := by exact_mod_cast hcount
    rw [hh, ← hc]
    congr 1
    have hh' : 0 < (α i : ℝ) := by rw [hc]; positivity
    field_simp [hh'.ne', (multiFactorial_pos (α-Finsupp.single i 1)).ne']
  · rw [ite_eq_right h]
    have h0 : α i = 0 := by
      by_contra h0
      apply h
      intro j
      rcases eq_or_ne j i with rfl | hj
      · rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
    simp [h0]

private theorem coeffwise_pderiv_norm (q : Measure (V ι)) (α : E ι) (i : ι) :
    MvPolynomial.pderiv i (MvPowerSeries.coeff α (normalizedSeries q)) =
      MvPowerSeries.coeff α (MvPowerSeries.monomial (Finsupp.single i 1) 1 * normalizedSeries q) := by
  unfold normalizedSeries
  rw [← mul_assoc, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [map_sum, MvPowerSeries.coeff_map, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, mul_zero, add_zero]
  apply sum_congr rfl
  intro it _
  rw [coeffwise_pderiv_exp]

omit [DecidableEq ι] in
private theorem eval_smooth (p : P ι) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (eval p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval_C_fn]; exact contDiff_const
  | add p q hp hq =>
    rw [eval_add_fn]
    exact hp.add hq
  | mul_X p j hp =>
    rw [eval_mul_X_fn]
    let J : V ι →L[ℝ] ℝ := EuclideanSpace.proj j
    exact hp.mul J.contDiff

private theorem partial_eval (p : P ι) (i : ι) (z : V ι) :
    partialD i (eval p) z = eval (MvPolynomial.pderiv i p) z := by
  have hconst (a : ℝ) : partialD i (fun _ : V ι => a) z = 0 := by simp [partialD]
  have hXi (j : ι) : partialD i (fun x : V ι => x j) z = if j=i then 1 else 0 := by
    let J : V ι →L[ℝ] ℝ := EuclideanSpace.proj j
    change fderiv ℝ J z (basisDir i) = _
    rw [J.fderiv]
    exact PiLp.single_apply 2 ℝ i 1 j
  have hprod {f g : V ι → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
      partialD i (fun x => f x*g x) z = partialD i f z*g z+f z*partialD i g z := by
    have h := hf.hasFDerivAt.mul hg.hasFDerivAt
    unfold partialD
    change fderiv ℝ (f*g) z (basisDir i) = _
    rw [h.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval_C_fn, MvPolynomial.pderiv_C]; simpa [eval] using hconst a
  | add p q hp hq =>
    have he : eval (p+q) = eval p + eval q := by
      funext x
      simp [eval]
    rw [he]
    unfold partialD at *
    rw [fderiv_add ((eval_smooth p).differentiable (by simp) z)
      ((eval_smooth q).differentiable (by simp) z)]
    simp only [add_apply,hp,hq,eval,map_add]
  | mul_X p j hp =>
    have he : eval (p*MvPolynomial.X j) = fun x => eval p x*x j := by
      funext x
      simp [eval]
    let J : V ι →L[ℝ] ℝ := EuclideanSpace.proj j
    have hd : DifferentiableAt ℝ (fun x : V ι => x j) z := J.differentiableAt
    rw [he, hprod ((eval_smooth p).differentiable (by simp) z) hd, hp,hXi,MvPolynomial.pderiv_mul]
    by_cases hij : j=i
    · subst j
      simp [eval, add_comm, mul_comm]
    · simp [eval, hij, MvPolynomial.pderiv_X_of_ne hij, mul_comm]

/-- Differentiating the actual normalized coefficient in a coordinate
is exactly multiplying the formal series by that coordinate's
formal variable. It preserves the normalization. -/
theorem partial_appell (q : Measure (V ι)) (α : E ι) (i : ι) (z : V ι) :
    partialD i (appell q α) z =
      if Finsupp.single i 1 ≤ α then appell q (α-Finsupp.single i 1) z else 0 := by
  unfold appell
  rw [partial_eval, coeffwise_pderiv_norm, MvPowerSeries.coeff_monomial_mul]
  split <;> simp [eval]

/-- Multi-index recording every position of an ordered derivative
tuple, including repeated coordinate labels. -/
def wordIndex : (n : ℕ) → (Fin n → ι) → E ι
  | 0, _ => 0
  | n+1, ix => Finsupp.single (ix 0) 1 + wordIndex n (Fin.tail ix)

def order (α : E ι) : ℕ := ∑ i, α i

omit [DecidableEq ι] in
private theorem order_mono {α β : E ι} (h : α ≤ β) : order α ≤ order β :=
  sum_le_sum fun i _ => h i

omit [DecidableEq ι] in
private theorem order_add (α β : E ι) : order (α+β) = order α+order β := by
  simp only [order,Finsupp.coe_add,Pi.add_apply,sum_add_distrib]

private theorem order_single (i : ι) : order (Finsupp.single i 1) = 1 := by
  classical
  simp [order,Finsupp.single_apply,Finset.sum_ite_eq]

theorem wordIndex_order (n : ℕ) (ix : Fin n → ι) : order (wordIndex n ix) = n := by
  induction n with
  | zero => simp [wordIndex,order]
  | succ n ih =>
    simp only [wordIndex,order_add,order_single,ih]
    omega

omit [DecidableEq ι] in
private theorem order_eq_of_le_eq {α β : E ι} (h : α ≤ β) (he : order α = order β) : α=β := by
  ext i
  apply le_antisymm (h i)
  by_contra! hi
  have hh : order α < order β :=
    sum_lt_sum (fun j _ => h j) ⟨i, mem_univ i, hi⟩
  omega

private theorem mixed_zero (n : ℕ) (ix : Fin n → ι) (z : V ι) :
    mixedPartial n ix (fun _ => 0) z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : partialD (ix 0) (fun _ : V ι => 0)=fun _ => 0 := by
      funext z
      simp [partialD]
    simp only [mixedPartial, h, ih]

/-- Coefficient shift for an arbitrary ordered family of positions.
This covers all mixed derivatives, not only repeated directions. -/
theorem mixed_appell (q : Measure (V ι)) (α : E ι)
    (n : ℕ) (ix : Fin n → ι) (z : V ι) :
    mixedPartial n ix (appell q α) z =
      if wordIndex n ix ≤ α then appell q (α-wordIndex n ix) z else 0 := by
  induction n generalizing α with
  | zero => simp [mixedPartial,wordIndex]
  | succ n ih =>
    let a : E ι := Finsupp.single (ix 0) 1
    let b : E ι := wordIndex n (Fin.tail ix)
    change mixedPartial n (Fin.tail ix) (partialD (ix 0) (appell q α)) z =
      if a+b ≤ α then appell q (α-(a+b)) z else 0
    by_cases ha : a ≤ α
    · have hp : partialD (ix 0) (appell q α) = appell q (α-a) := by
        funext y
        rw [partial_appell, ite_eq_left ha]
      rw [hp, ih]
      change (if b ≤ α-a then appell q (α-a-b) z else 0) = _
      have hab : b ≤ α-a ↔ a+b ≤ α := by rw [le_tsub_iff_right ha,add_comm b a]
      by_cases hb : b ≤ α-a
      · rw [ite_eq_left hb,ite_eq_left (hab.mp hb),← tsub_add_eq_tsub_tsub]
      · rw [ite_eq_right hb,ite_eq_right (fun h => hb (hab.mpr h))]
    · have hp : partialD (ix 0) (appell q α) = fun _ => 0 := by
        funext y
        rw [partial_appell, ite_eq_right ha]
      have h : ¬a+b ≤ α := fun hh => ha ((le_add_right le_rfl).trans hh)
      rw [hp,ite_eq_right h,mixed_zero]

/-- Lower-order derivatives of the genuine normalized coefficient
have zero expectation. -/
theorem mixed_appell_mean_zero (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (α : E ι) (n : ℕ) (hn : n < order α) (ix : Fin n → ι) :
    (∫ z, mixedPartial n ix (appell q α) z ∂q) = 0 := by
  simp_rw [mixed_appell]
  split
  · rename_i h
    rw [integral_appell q hq, ite_eq_right]
    intro he
    have hle : α ≤ wordIndex n ix := tsub_eq_zero_iff_le.mp he
    have hh := order_mono hle
    rw [wordIndex_order] at hh
    omega
  · simp

/-- At the total order, the exact top coefficient is the indicator of
a match of multi-indices. It is constant in position and symmetric
under reordering of coordinate slots. -/
theorem mixed_appell_top (q : Measure (V ι)) [IsProbabilityMeasure q] (α : E ι)
    (ix : Fin (order α) → ι) (z : V ι) :
    mixedPartial (order α) ix (appell q α) z =
      if wordIndex (order α) ix = α then 1 else 0 := by
  rw [mixed_appell]
  by_cases h : wordIndex (order α) ix ≤ α
  · have hh := order_eq_of_le_eq h (wordIndex_order (order α) ix)
    rw [ite_eq_left h, ite_eq_left hh,hh,tsub_self,appell_zero]
  · have hh : wordIndex (order α) ix ≠ α := fun he => h (le_of_eq he)
    rw [ite_eq_right h, ite_eq_right hh]

omit [DecidableEq ι] in
private theorem eval_memLp (q : Measure (V ι)) (hq : PolynomialMoments q) (p : P ι) :
    MemLp (eval p) 2 q := by
  apply (memLp_two_iff_integrable_sq ((eval_smooth p).continuous.aestronglyMeasurable)).mpr
  have he : (fun z => (eval p z)^2) = eval (p^2) := by
    funext z
    simp [eval]
  rw [he]
  exact hq _

private theorem mixed_appell_poly (q : Measure (V ι)) (α : E ι)
    (n : ℕ) (ix : Fin n → ι) :
    ∃ p : P ι, mixedPartial n ix (appell q α) = eval p := by
  by_cases h : wordIndex n ix ≤ α
  · exact ⟨_,funext fun z => by
        rw [mixed_appell, ite_eq_left h]
        rfl⟩
  · exact ⟨0,funext fun z => by rw [mixed_appell, ite_eq_right h]; simp [eval]⟩

/-- A checked L² Appell bound on the genuine coefficient, with all
mixed coordinate derivatives summed in the top tensor. -/
theorem appell_energy_le (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare q c)
    (α : E ι) :
    (∫ z, (appell q α z)^2 ∂q) ≤
      c^(order α) * ∑ ix : Fin (order α) → ι, (if wordIndex (order α) ix=α then (1:ℝ) else 0)^2 := by
  apply centered_tensor_energy_bound q hc hp
  · intro k hk ix
    obtain ⟨p, hp⟩ := mixed_appell_poly q α k ix
    rw [hp]
    exact (eval_smooth p).of_le (by simp)
  · intro k hk ix
    obtain ⟨p, hp⟩ := mixed_appell_poly q α k ix
    rw [hp]
    exact eval_memLp q hq p
  · exact mixed_appell_mean_zero q hq α
  · exact mixed_appell_top q α

open ColdStartV13.PosteriorMixedJets ColdStartV13.GaussianConvolution

private def obsConst (c : ℝ) : Observable (V ι) where
  val _ := c
  measurable := measurable_const
  exponent := 0
  bound := |c|
  nonneg := abs_nonneg _
  growth _ := by simp

private def obsAdd (X Y : Observable (V ι)) : Observable (V ι) where
  val z := X z+Y z
  measurable := X.measurable.add Y.measurable
  exponent := max X.exponent Y.exponent
  bound := X.bound+Y.bound
  nonneg := add_nonneg X.nonneg Y.nonneg
  growth z := by
    have hz : 1 ≤ 1+‖z‖ := by linarith [norm_nonneg z]
    calc
      _ ≤ |X z| + |Y z| := abs_add_le _ _
      _ ≤ _ := add_le_add (X.growth z) (Y.growth z)
      _ ≤ X.bound*(1+‖z‖)^(max X.exponent Y.exponent)+
            Y.bound*(1+‖z‖)^(max X.exponent Y.exponent) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_left _ _)) X.nonneg)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_right _ _)) Y.nonneg)
      _ = _ := by ring

private def jointObservable (F : V ι → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (a r : ℝ) :
    Sum ι ι → Observable (V ι)
  | .inl i => (obsConst (1/(Real.sqrt 2*r))).mul (dirObservable 1 (basisDir i))
  | .inr i => (obsConst (1/(a*(Real.sqrt 2*r)))).mul (scoreObservable F hF hLip (basisDir i))

/-- The genuine Euclidean graph coordinate map
A ↦ (A,∇F(A)/a)/(√2 r) used in v13 Appendix A. -/
def jointMap (F : V ι → ℝ) (a r : ℝ) (z : V ι) : V (Sum ι ι) :=
  WithLp.toLp 2 (fun
    | .inl i => z i/(Real.sqrt 2*r)
    | .inr i => fderiv ℝ F z (basisDir i)/(a*(Real.sqrt 2*r)))

theorem jointMap_position (F : V ι → ℝ) (a r : ℝ) (z : V ι) (i : ι) :
    jointMap F a r z (.inl i) = z i/(Real.sqrt 2*r) := rfl

theorem jointMap_score (F : V ι → ℝ) (a r : ℝ) (z : V ι) (i : ι) :
    jointMap F a r z (.inr i) = gradient F z i/(a*(Real.sqrt 2*r)) := by
  change fderiv ℝ F z (basisDir i)/_ = _
  rw [← inner_gradient_left, basisDir, EuclideanSpace.inner_single_right]
  simp

private theorem jointMap_eq_jointObservable (F : V ι → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (a r : ℝ) (j : Sum ι ι) (z : V ι) :
    jointMap F a r z j = jointObservable F hF hLip a r j z := by
  cases j with
  | inl i =>
    change z i/_ = (1/(Real.sqrt 2*r))*(inner ℝ z (basisDir i)/(1:ℝ)^2)
    rw [basisDir, EuclideanSpace.inner_single_right]
    simp [div_eq_mul_inv, mul_comm]
  | inr i =>
    change fderiv ℝ F z (basisDir i)/_ = (1/(a*(Real.sqrt 2*r)))*fderiv ℝ F z (basisDir i)
    rw [div_eq_mul_inv,one_div,mul_comm]

private theorem jointMap_measurable (F : V ι → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (a r : ℝ) :
    Measurable (jointMap F a r) := by
  have hc : Measurable (fun z : V ι => fun j : Sum ι ι => jointObservable F hF hLip a r j z) :=
    Measurable.of_eval fun j => (jointObservable F hF hLip a r j).measurable
  have he : jointMap F a r = fun z => WithLp.toLp 2 (fun j => jointObservable F hF hLip a r j z) :=
    funext fun z => PiLp.ext fun j => jointMap_eq_jointObservable F hF hLip a r j z
  rw [he]
  exact (PiLp.continuous_toLp 2 _).measurable.comp hc

private theorem polynomial_joint_observable (F : V ι → ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hLip : LipschitzWith l (fderiv ℝ F)) (a r : ℝ) (p : P (Sum ι ι)) :
    ∃ B : Observable (V ι), ∀ z, eval p (jointMap F a r z) = B z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨obsConst c, fun z => by simp [eval,obsConst]⟩
  | add p q hp hq =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hq
    exact ⟨obsAdd B C, fun z => by rw [eval_add_fn]; change eval p (jointMap F a r z)+eval q (jointMap F a r z) = _; rw [hB,hC]; rfl⟩
  | mul_X p j hp =>
    obtain ⟨B,hB⟩ := hp
    exact ⟨B.mul (jointObservable F hF hLip a r j), fun z => by
      rw [eval_mul_X_fn]
      change eval p (jointMap F a r z)*(jointMap F a r z) j = _
      rw [hB,jointMap_eq_jointObservable F hF hLip]
      rfl⟩

/-- The true prior-relative posterior, mapped by the true normalized
joint graph. This does not use an abstract moments law. -/
def jointLaw (μ : Measure (V ι)) (r : ℝ) (y : V ι) (F : V ι → ℝ) (a : ℝ) :
    Measure (V (Sum ι ι)) :=
  (posterior μ r y).map (jointMap F a r)

theorem jointLaw_isProbability (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (r : ℝ) (y : V ι) (F : V ι → ℝ) (a : ℝ) (hF : ContDiff ℝ 1 F)
    {l : NNReal} (hL : LipschitzWith l (fderiv ℝ F)) :
    IsProbabilityMeasure (jointLaw μ r y F a) := by
  have hi : Integrable (fun z : V ι => Real.exp (-‖z-y‖^2/(2*r^2))) μ := by
    have hm : Measurable (fun z : V ι => Real.exp (-‖z-y‖^2/(2*r^2))) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  let : IsProbabilityMeasure (posterior μ r y) := isProbabilityMeasure_tilted hi
  unfold jointLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (jointMap_measurable F hF hL a r).aemeasurable).mpr inferInstance

/-- Gaussian damping and prior score growth discharge all polynomial
moment hypotheses for the actual normalized joint law. -/
theorem jointLaw_polynomialMoments (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : V ι) (F : V ι → ℝ) (a : ℝ)
    (hF : ContDiff ℝ 1 F) {l : NNReal} (hL : LipschitzWith l (fderiv ℝ F)) :
    PolynomialMoments (jointLaw μ r y F a) := by
  intro p
  unfold jointLaw
  apply (integrable_map_measure (eval_smooth p).continuous.aestronglyMeasurable
    (jointMap_measurable F hF hL a r).aemeasurable).mpr
  obtain ⟨B, hB⟩ := polynomial_joint_observable F hF hL a r p
  have h : Integrable (fun z => |B z|) (posterior μ r y) := by
    have h := integrable_polynomial_envelope μ hr y (0 : V ι) B 0 (show (0:ℝ) ≤ 0 from le_rfl)
    have he : PosteriorJets.envelope B (dirObservable r (0 : V ι)) 0 0 = (fun z => |B z|) := by
      funext z
      simp [PosteriorJets.envelope]
    rwa [he] at h
  have h' : Integrable B (posterior μ r y) :=
    (integrable_norm_iff B.measurable.aestronglyMeasurable).mp (by simpa only [Real.norm_eq_abs] using h)
  exact h'.congr (ae_of_all _ fun z => (hB z).symm)

/-- At the real joint law, all normalized Appell coefficients have
zero expected lower mixed derivatives; each ordered group of top
derivatives returns the exact matching multi-index indicator. -/
theorem jointLaw_appell_certificates (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : V ι) (F : V ι → ℝ) (a : ℝ)
    (hF : ContDiff ℝ 1 F) {l : NNReal} (hL : LipschitzWith l (fderiv ℝ F))
    (α : E (Sum ι ι)) :
    let q := jointLaw μ r y F a
    (∀ n < order α, ∀ ix : Fin n → Sum ι ι,
        (∫ z, mixedPartial n ix (appell q α) z ∂q) = 0) ∧
    (∀ ix : Fin (order α) → Sum ι ι, ∀ z,
        mixedPartial (order α) ix (appell q α) z =
          if wordIndex (order α) ix = α then 1 else 0) := by
  intro q
  let : IsProbabilityMeasure q := jointLaw_isProbability μ r y F a hF hL
  refine ⟨mixed_appell_mean_zero q (jointLaw_polynomialMoments μ hr y F a hF hL) α,
    mixed_appell_top q α⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The ordered tuple index is the usual count of its coordinates. -/
theorem wordIndex_eq_sum (n : ℕ) (ix : Fin n → ι) :
    wordIndex n ix = ∑ j, Finsupp.single (ix j) 1 := by
  induction n with
  | zero => simp [wordIndex]
  | succ n ih =>
    rw [wordIndex,Fin.sum_univ_succ,ih]
    rfl

omit [Fintype ι] [DecidableEq ι] in
theorem wordIndex_permute (n : ℕ) (ix : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    wordIndex n (ix ∘ σ) = wordIndex n ix := by
  simp only [wordIndex_eq_sum,Function.comp_apply]
  exact Equiv.sum_comp σ (fun j => Finsupp.single (ix j) (1:ℕ))

/-- Instantiation of the checked tensor-energy iteration on the actual
joint law. The single remaining analytic premise here is Poincaré
for that joint law; all polynomial moments and all Appell lower
centering/top differentiation facts have been discharged. -/
theorem jointLaw_appell_energy_le (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : V ι) (F : V ι → ℝ) (a : ℝ)
    (hF : ContDiff ℝ 1 F) {l : NNReal} (hL : LipschitzWith l (fderiv ℝ F))
    {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare (jointLaw μ r y F a) c)
    (α : E (Sum ι ι)) :
    let q := jointLaw μ r y F a
    (∫ z, (appell q α z)^2 ∂q) ≤
      c^(order α) * ∑ ix : Fin (order α) → Sum ι ι,
        (if wordIndex (order α) ix=α then (1:ℝ) else 0)^2 := by
  intro q
  let : IsProbabilityMeasure q := jointLaw_isProbability μ r y F a hF hL
  exact appell_energy_le q (jointLaw_polynomialMoments μ hr y F a hF hL) hc hp α

omit [DecidableEq ι] in
private theorem sum_words_monomial (n : ℕ) :
    (∑ ix : Fin n → ι, (MvPolynomial.monomial (wordIndex n ix) 1 : P ι)) =
      (∑ i : ι, (MvPolynomial.X i : P ι))^n := by
  classical
  induction n with
  | zero =>
    let ix : Fin 0 → ι := Fin.elim0
    rw [Finset.sum_eq_single ix
      (fun j _ hj => (hj (Subsingleton.elim _ _)).elim)
      (fun hj => (hj (Finset.mem_univ _)).elim)]
    simp [wordIndex, MvPolynomial.monomial_zero']
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
    calc
      _ = ∑ it : ι × (Fin n → ι), (MvPolynomial.monomial (wordIndex (n+1) (e it)) 1 : P ι) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ i : ι, ∑ ix : Fin n → ι, MvPolynomial.X i * MvPolynomial.monomial (wordIndex n ix) 1 := by
        rw [Fintype.sum_prod_type]
        simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,wordIndex,Fin.cons_zero,Fin.tail_cons,
          MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul]
      _ = _ := by simp only [← mul_sum,ih,← sum_mul,pow_succ']

private def fiberWords (n : ℕ) (α : E ι) : Finset (Fin n → ι) :=
  Finset.univ.filter (fun ix => wordIndex n ix=α)

omit [DecidableEq ι] in
private theorem order_eq_finsupp_sum (α : E ι) :
    α.sum (fun _ n => n) = order α := by
  unfold order
  exact Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (by simp)

omit [DecidableEq ι] in
private theorem factorial_product_eq_finsupp (α : E ι) :
    (α.prod (fun _ n => n.factorial) : ℝ) = multiFactorial α := by
  rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (by simp)]
  simp [multiFactorial]

private theorem mul_card_fiberWords (n : ℕ) (α : E ι) (hn : order α=n) :
    multiFactorial α * (fiberWords n α).card = n.factorial := by
  have h := congrArg (fun p : P ι => p.coeff α) (sum_words_monomial (ι := ι) n)
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_sum_X_pow_of_fintype, order_eq_finsupp_sum, hn] at h
  have he : (∑ ix : Fin n → ι, if wordIndex n ix=α then (1:ℝ) else 0) = (fiberWords n α).card :=
    Finset.sum_boole _ _
  rw [he] at h
  rw [h]
  have hh := Nat.multinomial_spec α.support α
  change α.prod (fun _ n => n.factorial)*α.multinomial = (α.sum (fun _ n => n)).factorial at hh
  have hh' : (α.prod (fun _ n => n.factorial) : ℝ) * α.multinomial =
      ((α.sum (fun _ n => n)).factorial : ℝ) := by exact_mod_cast hh
  rwa [factorial_product_eq_finsupp, order_eq_finsupp_sum, hn] at hh'

private theorem weight_eq_inv_fiber (n : ℕ) (ix : Fin n → ι) :
    multiFactorial (wordIndex n ix)/(n.factorial : ℝ) =
      ((fiberWords n (wordIndex n ix)).card : ℝ)⁻¹ := by
  have h := mul_card_fiberWords n (wordIndex n ix) (wordIndex_order n ix)
  have hc : 0 < (fiberWords n (wordIndex n ix)).card := by
    apply card_pos.mpr
    exact ⟨ix, by simp [fiberWords]⟩
  have hc' : ((fiberWords n (wordIndex n ix)).card : ℝ) ≠ 0 := by
    exact_mod_cast hc.ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  exact h

/-- The contraction P_n:T for the actual normalized coefficient tensor.
The exact weight converts multi-index monomial coefficients to entries
of an ordered symmetric tensor. -/
def contractPoly (q : Measure (V ι)) (n : ℕ) (T : (Fin n → ι) → ℝ) : P ι :=
  ∑ ix, (T ix*multiFactorial (wordIndex n ix)/(n.factorial : ℝ)) •
    MvPowerSeries.coeff (wordIndex n ix) (normalizedSeries q)

def contract (q : Measure (V ι)) (n : ℕ) (T : (Fin n → ι) → ℝ) : V ι → ℝ :=
  eval (contractPoly q n T)

private def mixedPoly : (k : ℕ) → (Fin k → ι) → P ι →ₗ[ℝ] P ι
  | 0, _ => LinearMap.id
  | k+1, ix => (mixedPoly k (Fin.tail ix)).comp (MvPolynomial.pderiv (ix 0)).toLinearMap

private theorem mixed_eval (k : ℕ) (ix : Fin k → ι) (p : P ι) :
    mixedPartial k ix (eval p) = eval (mixedPoly k ix p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have h : partialD (ix 0) (eval p) = eval (MvPolynomial.pderiv (ix 0) p) :=
      funext (partial_eval p (ix 0))
    change mixedPartial k (Fin.tail ix) (partialD (ix 0) (eval p)) = _
    rw [h,ih]
    rfl

private theorem mixed_contract (q : Measure (V ι)) (n : ℕ) (T : (Fin n → ι) → ℝ)
    (k : ℕ) (ix : Fin k → ι) (z : V ι) :
    mixedPartial k ix (contract q n T) z =
      ∑ j : Fin n → ι, (T j*multiFactorial (wordIndex n j)/(n.factorial : ℝ)) *
        mixedPartial k ix (appell q (wordIndex n j)) z := by
  have he (j : Fin n → ι) : mixedPartial k ix (appell q (wordIndex n j)) =
      eval (mixedPoly k ix (MvPowerSeries.coeff (wordIndex n j) (normalizedSeries q))) := mixed_eval ..
  unfold contract
  rw [mixed_eval]
  simp only [he,contractPoly,map_sum,map_smul]
  simp only [eval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]

theorem mixed_contract_mean_zero (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (n : ℕ) (T : (Fin n → ι) → ℝ)
    (k : ℕ) (hk : k<n) (ix : Fin k → ι) :
    (∫ z, mixedPartial k ix (contract q n T) z ∂q) = 0 := by
  simp_rw [mixed_contract]
  rw [integral_finsetSum Finset.univ]
  · have h0 (j : Fin n → ι) : (∫ z, mixedPartial k ix (appell q (wordIndex n j)) z ∂q) = 0 :=
      mixed_appell_mean_zero q hq _ k (by rw [wordIndex_order]; exact hk) ix
    simp_rw [integral_const_mul,h0,mul_zero,sum_const_zero]
  · intro j _
    rw [show mixedPartial k ix (appell q (wordIndex n j)) =
        eval (mixedPoly k ix (MvPowerSeries.coeff (wordIndex n j) (normalizedSeries q))) from mixed_eval ..]
    exact (hq _).const_mul _

/-- The top tensor of the exact contraction is the average over all
ordered words with the same multi-index, hence is symmetric. -/
theorem mixed_contract_top (q : Measure (V ι)) [IsProbabilityMeasure q]
    (n : ℕ) (T : (Fin n → ι) → ℝ) (ix : Fin n → ι) (z : V ι) :
    mixedPartial n ix (contract q n T) z =
      (∑ j ∈ fiberWords n (wordIndex n ix), T j)/((fiberWords n (wordIndex n ix)).card : ℝ) := by
  rw [mixed_contract]
  have htop (j : Fin n → ι) :
      mixedPartial n ix (appell q (wordIndex n j)) z =
        if wordIndex n ix = wordIndex n j then 1 else 0 := by
    generalize hα : wordIndex n j = α
    have h : n=order α := (wordIndex_order n j).symm.trans (congrArg order hα)
    subst n
    exact mixed_appell_top q α ix z
  simp_rw [htop]
  have he (j : Fin n → ι) :
      T j*multiFactorial (wordIndex n j)/(n.factorial : ℝ) *
          (if wordIndex n ix = wordIndex n j then (1:ℝ) else 0) =
        if wordIndex n j = wordIndex n ix then
          T j/((fiberWords n (wordIndex n ix)).card : ℝ) else 0 := by
    by_cases h : wordIndex n j = wordIndex n ix
    · rw [ite_eq_left h,ite_eq_left h.symm,mul_one,mul_div_assoc,weight_eq_inv_fiber,h,div_eq_mul_inv]
    · simp [h,Ne.symm h]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.sum_div]
  rfl

/-- Averaging over the words of a fixed multi-index is contractive in
Hilbert–Schmidt energy. This uses every fiber, including repetitions. -/
private theorem fiber_average_energy_le (n : ℕ) (T : (Fin n → ι) → ℝ) :
    (∑ ix : Fin n → ι, ((∑ j ∈ fiberWords n (wordIndex n ix), T j)/
      ((fiberWords n (wordIndex n ix)).card : ℝ))^2) ≤ ∑ ix, (T ix)^2 := by
  classical
  let I := (Finset.univ : Finset (Fin n → ι)).image (wordIndex n)
  let f (α : E ι) := (∑ j ∈ fiberWords n α, T j)/((fiberWords n α).card : ℝ)
  have hmem (j : Fin n → ι) (_ : j ∈ (Finset.univ : Finset (Fin n → ι))) : wordIndex n j ∈ I :=
    mem_image_of_mem _ (mem_univ _)
  change (∑ ix, (f (wordIndex n ix))^2) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmem (fun j => (f (wordIndex n j))^2),
    ← Finset.sum_fiberwise_of_maps_to hmem (fun j => (T j)^2)]
  apply sum_le_sum
  intro α ha
  change (∑ j ∈ fiberWords n α, (f (wordIndex n j))^2) ≤ ∑ j ∈ fiberWords n α, (T j)^2
  have he (j : Fin n → ι) (hj : j ∈ fiberWords n α) : (f (wordIndex n j))^2 = (f α)^2 := by
    have hh : wordIndex n j=α := (mem_filter.mp hj).2
    rw [hh]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  let k : ℝ := (fiberWords n α).card
  have hk : 0 < k := by
    obtain ⟨j,hj,hja⟩ := mem_image.mp ha
    have hh : 0 < (fiberWords n α).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hja⟩⟩
    change 0 < ((fiberWords n α).card : ℝ)
    exact_mod_cast hh
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (fiberWords n α) (fun _ => (1:ℝ)) T
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hb
  change (∑ j ∈ fiberWords n α, T j)^2 ≤ k * ∑ j ∈ fiberWords n α, (T j)^2 at hb
  change k*((∑ j ∈ fiberWords n α, T j)/k)^2 ≤ _
  rw [div_pow]
  exact le_of_mul_le_mul_left (by
    have hh : k*(k*((∑ j ∈ fiberWords n α, T j)^2/k^2)) = (∑ j ∈ fiberWords n α, T j)^2 := by
      field_simp
    rwa [hh]) hk

/-- The Appendix A Appell energy estimate for the exact normalized
exponential contraction. All rotations/repetitions of the derivative
slots participate in the Hilbert–Schmidt bound. -/
theorem contract_energy_le (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare q c)
    (n : ℕ) (T : (Fin n → ι) → ℝ) :
    (∫ z, (contract q n T z)^2 ∂q) ≤ c^n * ∑ ix, (T ix)^2 := by
  let B : (Fin n → ι) → ℝ := fun ix =>
    (∑ j ∈ fiberWords n (wordIndex n ix), T j)/((fiberWords n (wordIndex n ix)).card : ℝ)
  refine (centered_tensor_energy_bound q hc hp n (contract q n T) B ?_ ?_ ?_ ?_).trans ?_
  · intro k hk ix
    unfold contract
    rw [mixed_eval]
    exact (eval_smooth _).of_le (by simp)
  · intro k hk ix
    unfold contract
    rw [mixed_eval]
    exact eval_memLp q hq _
  · exact mixed_contract_mean_zero q hq n T
  · exact mixed_contract_top q n T
  · exact mul_le_mul_of_nonneg_left (fiber_average_energy_le n T) (pow_nonneg hc _)

/-- Exact manuscript contraction bound on the genuine joint posterior;
only the Poincaré inequality of the real joint law is an input. -/
theorem jointLaw_contract_energy_le (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (y : V ι) (F : V ι → ℝ) (a : ℝ)
    (hF : ContDiff ℝ 1 F) {l : NNReal} (hL : LipschitzWith l (fderiv ℝ F))
    {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare (jointLaw μ r y F a) c)
    (n : ℕ) (T : (Fin n → Sum ι ι) → ℝ) :
    (∫ z, (contract (jointLaw μ r y F a) n T z)^2 ∂jointLaw μ r y F a) ≤
      c^n * ∑ ix, (T ix)^2 := by
  let : IsProbabilityMeasure (jointLaw μ r y F a) := jointLaw_isProbability μ r y F a hF hL
  exact contract_energy_le _ (jointLaw_polynomialMoments μ hr y F a hF hL) hc hp n T

end

end ColdStartV13.AppellCoefficients
