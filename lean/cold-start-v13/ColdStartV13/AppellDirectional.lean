import ColdStartV13.CumulantAnalytic
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Directional specialization of the actual normalized Appell series

Collapse the finitely many input indeterminates to one after rescaling
by a direction. The exact multinomial multiplicities convert the
multivariate monomial coefficients into the ordered-word contraction.

The checked directional specialize-and-integrate identity identifies
the normalized scalar log MGF from `CumulantAnalytic` with the actual
multivariate polynomial coefficients from `CumulantMajorant`. It gives
the ordinary mixed rank-one factorial estimate, and the scaled
rank-one posterior force bound. The independent full Fréchet
identification and downstream transport estimates are not claimed.
-/

namespace ColdStartV13.AppellDirectional

open ColdStartV13.GaussianSobolev ColdStartV13.AppellCoefficients
open ColdStartV13.CumulantMajorant ColdStartV13.CumulantAnalytic
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped PowerSeries ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Specialize the variables `X_i` to `u_i X` without evaluating or
converging the formal series. -/
def along {R : Type*} [CommSemiring R] (u : ι → R) : MvPowerSeries ι R →+* R⟦X⟧ :=
  (MvPowerSeries.rename (fun _ : ι => () : ι → Unit)).toRingHom.comp (MvPowerSeries.rescale u)

omit [DecidableEq ι] in
private theorem mapDomain_unit (α : E ι) :
    Finsupp.mapDomain (fun _ : ι => ()) α = Finsupp.single () (order α) := by
  let β := Finsupp.mapDomain (fun _ : ι => ()) α
  have hd : β.degree = order α := by rw [Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]; rfl
  have ht : β () = order α := by simpa only [Finsupp.degree_eq_sum,Fintype.sum_unique] using hd
  exact (Finsupp.unique_single β).trans (congrArg (Finsupp.single ()) ht)

private def degreeFiber (n : ℕ) : Finset (E ι) :=
  (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain (fun _ : ι => ())) (Finsupp.single () n)).toFinset

omit [DecidableEq ι] in
private theorem mem_degreeFiber {α : E ι} {n : ℕ} :
    α ∈ degreeFiber n ↔ order α = n := by
  simp [degreeFiber,mapDomain_unit]

omit [DecidableEq ι] in
private theorem coeff_along {R : Type*} [CommSemiring R] (u : ι → R)
    (p : MvPowerSeries ι R) (n : ℕ) :
    PowerSeries.coeff n (along u p) = ∑ α ∈ degreeFiber n,
      (α.prod fun i k => (u i)^k) * MvPowerSeries.coeff α p := by
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.rename (fun _ : ι => ()) (MvPowerSeries.rescale u p)) = _
  rw [MvPowerSeries.coeff_rename]
  simp only [degreeFiber,MvPowerSeries.coeff_rescale]

omit [Fintype ι] [DecidableEq ι] in
private theorem wordIndex_prod {R : Type*} [CommMonoid R] (u : ι → R) (n : ℕ) (j : Fin n → ι) :
    (wordIndex n j).prod (fun i k => (u i)^k) = ∏ k, u (j k) := by
  classical
  induction n with
  | zero => simp [wordIndex]
  | succ n ih =>
    have h₁ := Finsupp.prod_single_index (a := j 0) (b := (1:ℕ))
      (h := fun i k => (u i)^k) (pow_zero _)
    rw [wordIndex, Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add ..),
      h₁,pow_one,ih,Fin.prod_univ_succ]
    rfl

omit [DecidableEq ι] in
private theorem sum_words_monomial (n : ℕ) :
    (∑ ix : Fin n → ι, (MvPolynomial.monomial (wordIndex n ix) 1 : P ι)) =
      (∑ i : ι, MvPolynomial.X i)^n := by
  classical
  induction n with
  | zero => simp [wordIndex]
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
  classical
  have h := congrArg (fun p : P ι => p.coeff α) (sum_words_monomial (ι := ι) n)
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_sum_X_pow_of_fintype, order_eq_finsupp_sum, hn] at h
  have he : (∑ ix : Fin n → ι, if wordIndex n ix=α then (1:ℝ) else 0) = (fiberWords n α).card :=
    Finset.sum_boole _ _
  rw [he,ite_true] at h
  rw [h]
  have hh := Nat.multinomial_spec α.support α
  change α.prod (fun _ n => n.factorial)*α.multinomial = (α.sum (fun _ n => n)).factorial at hh
  have hh' : (α.prod (fun _ n => n.factorial) : ℝ) * α.multinomial =
      ((α.sum (fun _ n => n)).factorial : ℝ) := by exact_mod_cast hh
  rwa [factorial_product_eq_finsupp, order_eq_finsupp_sum, hn] at hh'

/-- Exact ordered-word coefficient after scalar specialization. -/
theorem coeff_along_words (u : ι → ℝ) (p : MvPowerSeries ι ℝ) (n : ℕ) :
    PowerSeries.coeff n (along u p) = ∑ ix : Fin n → ι,
      (∏ k, u (ix k))*wordWeight n ix*MvPowerSeries.coeff (wordIndex n ix) p := by
  classical
  rw [coeff_along,← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → ι))) (t := degreeFiber n)
    (g := wordIndex n) (fun ix _ => mem_degreeFiber.mpr (wordIndex_order n ix))]
  apply sum_congr rfl
  intro α hα
  have hz : multiFactorial α * (fiberWords n α).card = n.factorial :=
    mul_card_fiberWords n α (mem_degreeFiber.mp hα)
  have hsum : (∑ ix ∈ fiberWords n α,
      (∏ k, u (ix k))*wordWeight n ix*MvPowerSeries.coeff (wordIndex n ix) p) =
      ∑ _ix ∈ fiberWords n α,
        (α.prod fun i k => (u i)^k)*(multiFactorial α/(n.factorial : ℝ))*MvPowerSeries.coeff α p := by
    apply sum_congr rfl
    intro ix h
    have he : wordIndex n ix = α := (mem_filter.mp h).2
    rw [← wordIndex_prod,wordWeight,he]
  change _ = ∑ ix ∈ fiberWords n α, _
  rw [hsum,sum_const,nsmul_eq_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hz]
  ring

omit [DecidableEq ι] in
private theorem map_along {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : ι → R) (p : MvPowerSeries ι R) :
    (along u p).map f = along (f ∘ u) (MvPowerSeries.map f p) := by
  ext n
  rw [PowerSeries.coeff_map,coeff_along,coeff_along,map_sum]
  apply sum_congr rfl
  intro α _
  rw [map_mul,Finsupp.prod,map_prod,MvPowerSeries.coeff_map]
  congr 1
  exact prod_congr rfl (fun i _ => map_pow _ _ _)

/-- The normalized Appell polynomial contraction in a rank-one
direction is the literal coefficient of the specialized multivariate
normalized exponential. -/
theorem contract_eq_coeff_along (q : Measure (V ι)) (z u : V ι) (n : ℕ) :
    contract q n (fun ix => ∏ j, u (ix j)) z =
      PowerSeries.coeff n (along (fun i => u i)
        (MvPowerSeries.map (MvPolynomial.eval (fun i => z i)) (normalizedSeries q))) := by
  rw [coeff_along_words]
  unfold contract contractPoly
  simp only [eval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
    MvPowerSeries.coeff_map,wordWeight]
  apply sum_congr rfl
  intro ix _
  ring

omit [DecidableEq ι] in
private theorem sum_prod_words_pow (f : ι → ℝ) (n : ℕ) :
    (∑ ix : Fin n → ι, ∏ k, f (ix k)) = (∑ i, f i)^n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
    calc
      _ = ∑ it : ι × (Fin n → ι), ∏ k, f (e it k) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ i : ι, ∑ ix : Fin n → ι, f i * (∏ k, f (ix k)) := by
        rw [Fintype.sum_prod_type]
        simp only [Fin.prod_univ_succ,e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
      _ = _ := by simp only [← mul_sum,ih,← sum_mul,pow_succ']

omit [DecidableEq ι] in
private theorem multiFactorial_ne_zero (α : E ι) : multiFactorial α ≠ 0 := by
  unfold multiFactorial
  positivity

/-- The actual univariate formal exponential with the specified real
linear argument. -/
def formalExp (u z : V ι) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => (inner ℝ u z)^n/(n.factorial : ℝ)

/-- The true marginal scalar moments, normalized as exponential formal
coefficients. -/
def scalarMoment (q : Measure (V ι)) (u : V ι) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => (∫ z, (inner ℝ u z)^n ∂q)/(n.factorial : ℝ)

private theorem along_expSeries (z u : V ι) :
    along (fun i => u i) (MvPowerSeries.map (MvPolynomial.eval (fun i => z i)) expSeries) =
      formalExp u z := by
  ext n
  rw [coeff_along_words,formalExp,PowerSeries.coeff_mk,PiLp.inner_apply]
  simp only [Real.inner_apply,MvPowerSeries.coeff_map,show ∀ α : E ι, MvPowerSeries.coeff α expSeries =
    MvPolynomial.monomial α (multiFactorial α)⁻¹ from fun _ => rfl,MvPolynomial.eval_monomial,
    wordWeight,wordIndex_prod]
  calc
    _ = ∑ ix : Fin n → ι, (∏ k, (u (ix k))*(z (ix k)))/(n.factorial : ℝ) := by
      apply sum_congr rfl
      intro ix _
      rw [prod_mul_distrib]
      have hf := multiFactorial_ne_zero (wordIndex n ix)
      field_simp
    _ = _ := by rw [← sum_div,sum_prod_words_pow (fun i => u i * z i) n]

/-- Taking the true marginal coefficients commutes with the finite
specialization, with integrability supplied by polynomial moments. -/
theorem along_momentSeries (q : Measure (V ι)) (hq : PolynomialMoments q) (u : V ι) :
    along (fun i => u i) (momentSeries q) = scalarMoment q u := by
  ext n
  rw [coeff_along_words,scalarMoment,PowerSeries.coeff_mk]
  have hm (ix : Fin n → ι) : MvPowerSeries.coeff (wordIndex n ix) (momentSeries q) =
      ∫ z, eval (MvPowerSeries.coeff (wordIndex n ix) expSeries) z ∂q := rfl
  simp_rw [hm,← integral_const_mul]
  rw [← integral_finsetSum _ (fun ix _ => (hq _).const_mul _),← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    have hh := congrArg (PowerSeries.coeff n) (along_expSeries z u)
    rw [coeff_along_words,formalExp,PowerSeries.coeff_mk] at hh
    simp only [MvPowerSeries.coeff_map] at hh
    exact hh

omit [DecidableEq ι] in
private theorem moment_one (q : Measure (V ι)) [IsProbabilityMeasure q] :
    MvPowerSeries.constantCoeff (momentSeries q) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (∫ z, eval (MvPolynomial.monomial 0 (multiFactorial (0:E ι))⁻¹) z ∂q) = 1
  simp [eval,multiFactorial,MvPolynomial.monomial_zero']

/-- Full scalar specialization of the multivariate normalized Appell
series: the actual marginal denominator specializes to the true scalar
moment series, and its inverse remains the exact inverse. -/
theorem along_normalizedSeries (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (z u : V ι) :
    along (fun i => u i) (MvPowerSeries.map (MvPolynomial.eval (fun i => z i)) (normalizedSeries q)) =
      formalExp u z * (scalarMoment q u)⁻¹ := by
  rw [normalizedSeries,map_mul,map_mul,along_expSeries]
  have hE : (MvPowerSeries.map (MvPolynomial.eval (fun i => z i))).comp (MvPowerSeries.map MvPolynomial.C) =
      RingHom.id (MvPowerSeries ι ℝ) := by
    rw [← MvPowerSeries.map_comp]
    change MvPowerSeries.map ((MvPolynomial.eval (fun i => z i)).comp MvPolynomial.C) = _
    rw [show (MvPolynomial.eval (fun i => z i)).comp MvPolynomial.C = RingHom.id ℝ by ext c; simp]
    exact MvPowerSeries.map_id
  have hcomp := DFunLike.congr_fun hE ((momentSeries q)⁻¹)
  change MvPowerSeries.map (MvPolynomial.eval (fun i => z i))
      (MvPowerSeries.map MvPolynomial.C (momentSeries q)⁻¹) = (momentSeries q)⁻¹ at hcomp
  rw [hcomp]
  congr 1
  have h0 : PowerSeries.constantCoeff (scalarMoment q u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,scalarMoment,PowerSeries.coeff_mk]
    simp
  conv_rhs => rw [← one_mul ((scalarMoment q u)⁻¹)]
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (φ₂ := 1) (by simp [h0])).mpr
  rw [← along_momentSeries q hq, ← map_mul,
    MvPowerSeries.inv_mul_cancel _ (by simp [moment_one]),map_one]

/-- The true normalized scalar Appell coefficient is exactly the
rank-one contraction of the original multivariate tensor, not a new
coefficient procedure. -/
theorem contract_rankOne_scalarCoeff (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (u z : V ι) (n : ℕ) :
    contract q n (fun ix => ∏ j, u (ix j)) z =
      PowerSeries.coeff n (formalExp u z * (scalarMoment q u)⁻¹) := by
  rw [contract_eq_coeff_along,along_normalizedSeries q hq]

private def pairSeries (A B : ℝ⟦X⟧) : BiSeries ℝ :=
  A.map PowerSeries.C * PowerSeries.C B

private theorem coeff_pairSeries (A B : ℝ⟦X⟧) (m n : ℕ) :
    bicoeff (pairSeries A B) m n = PowerSeries.coeff m A * PowerSeries.coeff n B := by
  unfold bicoeff pairSeries
  rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_map,PowerSeries.coeff_C_mul]

private theorem pairSeries_mul (A B C D : ℝ⟦X⟧) :
    pairSeries (A*C) (B*D) = pairSeries A B * pairSeries C D := by
  simp only [pairSeries,map_mul]
  ring

private def integrateBi (q : Measure (V ι)) (P : V ι → BiSeries ℝ) : BiSeries ℝ :=
  PowerSeries.mk fun m => PowerSeries.mk fun n => ∫ z, bicoeff (P z) m n ∂q

omit [DecidableEq ι] in
private theorem bicoeff_integrateBi (q : Measure (V ι)) (P : V ι → BiSeries ℝ) (m n : ℕ) :
    bicoeff (integrateBi q P) m n = ∫ z, bicoeff (P z) m n ∂q := by
  simp only [bicoeff,integrateBi,PowerSeries.coeff_mk]

private theorem bicoeff_mul (P Q : BiSeries ℝ) (m n : ℕ) :
    bicoeff (P*Q) m n = ∑ a ∈ antidiagonal m, ∑ b ∈ antidiagonal n,
      bicoeff P a.1 b.1 * bicoeff Q a.2 b.2 := by
  unfold bicoeff
  rw [PowerSeries.coeff_mul,map_sum]
  simp_rw [PowerSeries.coeff_mul]

omit [DecidableEq ι] in
private theorem integrateBi_mul (q : Measure (V ι)) (P : V ι → BiSeries ℝ) (Q : BiSeries ℝ)
    (hq : ∀ m n, Integrable (fun z => bicoeff (P z) m n) q) :
    integrateBi q (fun z => P z*Q) = integrateBi q P*Q := by
  ext m n
  change bicoeff (integrateBi q (fun z => P z*Q)) m n = bicoeff (integrateBi q P*Q) m n
  rw [bicoeff_integrateBi,bicoeff_mul]
  simp_rw [bicoeff_mul]
  have hi (a b : ℕ × ℕ) : Integrable (fun z => bicoeff (P z) a.1 b.1 * bicoeff Q a.2 b.2) q :=
    (hq _ _).mul_const _
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  apply sum_congr rfl
  intro b _
  rw [integral_mul_const,bicoeff_integrateBi]

private def linearPolynomial (u : V ι) : P ι := ∑ i, MvPolynomial.C (u i)*MvPolynomial.X i

omit [DecidableEq ι] in
private theorem eval_linearPolynomial (u z : V ι) : eval (linearPolynomial u) z = inner ℝ u z := by
  simp [eval,linearPolynomial,PiLp.inner_apply,mul_comm]

omit [DecidableEq ι] in
private theorem integrable_pairExp (q : Measure (V ι)) (hq : PolynomialMoments q)
    (u v : V ι) (m n : ℕ) :
    Integrable (fun z => bicoeff (pairSeries (formalExp u z) (formalExp v z)) m n) q := by
  simp_rw [coeff_pairSeries,formalExp,PowerSeries.coeff_mk]
  have he : (fun z => (inner ℝ u z)^m/(m.factorial : ℝ)*((inner ℝ v z)^n/(n.factorial : ℝ))) =
      eval ((MvPolynomial.C ((m.factorial : ℝ)⁻¹)*(linearPolynomial u)^m)*
        (MvPolynomial.C ((n.factorial : ℝ)⁻¹)*(linearPolynomial v)^n)) := by
    funext z
    simp only [eval,map_mul,map_pow,MvPolynomial.eval_C]
    rw [show (MvPolynomial.eval (fun i => z i)) (linearPolynomial u) = _ from eval_linearPolynomial u z,
      show (MvPolynomial.eval (fun i => z i)) (linearPolynomial v) = _ from eval_linearPolynomial v z]
    ring
  rw [he]
  exact hq _

omit [DecidableEq ι] in
private theorem integrateBi_pairExp (q : Measure (V ι)) (u v : V ι) :
    integrateBi q (fun z => pairSeries (formalExp u z) (formalExp v z)) = rawMomentBiSeries q u v := by
  ext m n
  change bicoeff (integrateBi q (fun z => pairSeries (formalExp u z) (formalExp v z))) m n =
    bicoeff (rawMomentBiSeries q u v) m n
  rw [bicoeff_integrateBi]
  simp_rw [coeff_pairSeries,formalExp,PowerSeries.coeff_mk]
  simp only [rawMomentBiSeries,bicoeff,PowerSeries.coeff_mk,twoJet,zero_mul,add_zero,Real.exp_zero,mul_one]
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by ring)

omit [DecidableEq ι] in
private theorem coeff_scalarMoment_zero (q : Measure (V ι)) [IsProbabilityMeasure q] (u : V ι) :
    PowerSeries.constantCoeff (scalarMoment q u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,scalarMoment,PowerSeries.coeff_mk]
  simp

private theorem contract_rankOne_zero (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (u z : V ι) : contract q 0 (fun ix => ∏ j, u (ix j)) z = 1 := by
  rw [contract_rankOne_scalarCoeff q hq,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
    PowerSeries.constantCoeff_inv,coeff_scalarMoment_zero,inv_one,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    formalExp,PowerSeries.coeff_mk]
  simp

private theorem integral_contract_rankOne (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (u : V ι) (n : ℕ) (hn : 0<n) :
    (∫ z, contract q n (fun ix => ∏ j, u (ix j)) z ∂q) = 0 := by
  unfold contract contractPoly
  simp only [eval,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
  rw [integral_finsetSum _]
  · apply sum_eq_zero
    intro ix _
    rw [integral_const_mul,show (fun z => (MvPolynomial.eval fun i => z i)
      (MvPowerSeries.coeff (wordIndex n ix) (normalizedSeries q))) = appell q (wordIndex n ix) from rfl,
      integral_appell q hq,ite_eq_right,mul_zero]
    intro he
    have hv := congrArg order he
    rw [wordIndex_order] at hv
    have hz : order (0 : E ι) = 0 := by simp [order]
    omega
  · intro ix _
    exact (hq _).const_mul _

/-- Regard the two multi-index groups as two real rank-one directions.
This is a coefficient-ring homomorphism, so it commutes with finite
products and with formal logarithm at the normalized series. -/
def evalDirections (u v : V ι) : P (Sum ι ι) →+* ℝ :=
  MvPolynomial.eval (Sum.elim (fun i => u i) (fun i => v i))

/-- The full normalized polynomial Appell series, evaluated on two
actual directions, is exactly the normalized scalar moment series
in those two directions. -/
theorem mixedPolynomialSeries_evalDirections (q : Measure (V ι)) [IsProbabilityMeasure q]
    (hq : PolynomialMoments q) (u v : V ι) :
    ((1+mixedPolynomialSeries q).map (PowerSeries.map (evalDirections u v))) =
      rawMomentBiSeries q u v * pairSeries ((scalarMoment q u)⁻¹) ((scalarMoment q v)⁻¹) := by
  let S := fun z => pairSeries (formalExp u z*(scalarMoment q u)⁻¹)
    (formalExp v z*(scalarMoment q v)⁻¹)
  have heS : integrateBi q S = rawMomentBiSeries q u v * pairSeries ((scalarMoment q u)⁻¹) ((scalarMoment q v)⁻¹) := by
    dsimp [S]
    simp_rw [pairSeries_mul]
    rw [integrateBi_mul q _ _ (integrable_pairExp q hq u v),integrateBi_pairExp]
  rw [← heS]
  ext m n
  change bicoeff (((1+mixedPolynomialSeries q).map (PowerSeries.map (evalDirections u v)))) m n =
    bicoeff (integrateBi q S) m n
  rw [bicoeff_integrateBi]
  simp_rw [S,coeff_pairSeries,← contract_rankOne_scalarCoeff q hq]
  have he (P : BiSeries (P (Sum ι ι))) :
      bicoeff (P.map (PowerSeries.map (evalDirections u v))) m n =
      evalDirections u v (bicoeff P m n) := by
    simp only [bicoeff,PowerSeries.coeff_map]
  rw [he]
  have hP : bicoeff (mixedPolynomialSeries q) m n =
      if m=0 ∨ n=0 then 0 else tensorPoly m n (appMoment q m n) := by
    simp [bicoeff,mixedPolynomialSeries]
  have h1 : bicoeff (1 : BiSeries (P (Sum ι ι))) m n = if m=0 ∧ n=0 then 1 else 0 := by
    by_cases hm : m=0 <;> by_cases hn : n=0 <;> simp [bicoeff,PowerSeries.coeff_one,hm,hn]
  rw [show bicoeff (1+mixedPolynomialSeries q) m n =
    bicoeff 1 m n + bicoeff (mixedPolynomialSeries q) m n by simp [bicoeff],h1,hP]
  by_cases hm : m=0 <;> by_cases hn : n=0
  · rw [ite_eq_left ⟨hm,hn⟩,ite_eq_left (Or.inl hm),add_zero,map_one,hm,hn]
    simp_rw [contract_rankOne_zero q hq]
    simp
  · rw [ite_eq_right (fun h => hn h.2),ite_eq_left (Or.inl hm),add_zero,map_zero,hm]
    simp_rw [contract_rankOne_zero q hq,one_mul]
    exact (integral_contract_rankOne q hq v n (Nat.pos_of_ne_zero hn)).symm
  · rw [ite_eq_right (fun h => hm h.1),ite_eq_left (Or.inr hn),add_zero,map_zero,hn]
    simp_rw [contract_rankOne_zero q hq,mul_one]
    exact (integral_contract_rankOne q hq u m (Nat.pos_of_ne_zero hm)).symm
  · rw [ite_eq_right (fun h => hm h.1),ite_eq_right (not_or.mpr ⟨hm,hn⟩),zero_add]
    let z : V (Sum ι ι) := WithLp.toLp 2 (Sum.elim (fun i => u i) (fun i => v i))
    exact appMoment_poly_eval q hq m n z

open ColdStartV13.JointPoincare

private theorem joint_scalarMoment_left (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) :
    let p := jointLaw μ r y F a
    scalarMoment p u = taylor (fun s => mgfTwo p u v s 0) := by
  intro p
  ext n
  have h := jointLaw_mgfTwo_mixed_deriv μ F ha hL hr y u v n 0 0 0
  change iteratedDeriv 0 (fun b => iteratedDeriv n (fun c => mgfTwo p u v c b) 0) 0 = _ at h
  simp only [iteratedDeriv_zero,twoJet,pow_zero,mul_one,zero_mul,add_zero,Real.exp_zero] at h
  simpa only [scalarMoment,taylor,PowerSeries.coeff_mk] using congrArg (fun t : ℝ => t / n.factorial) h.symm

private theorem joint_scalarMoment_right (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) :
    let p := jointLaw μ r y F a
    scalarMoment p v = taylor (fun t => mgfTwo p u v 0 t) := by
  intro p
  ext n
  have h := jointLaw_mgfTwo_mixed_deriv μ F ha hL hr y u v 0 n 0 0
  change iteratedDeriv n (fun b => iteratedDeriv 0 (fun c => mgfTwo p u v c b) 0) 0 = _ at h
  simp only [iteratedDeriv_zero,twoJet,pow_zero,one_mul,mul_one,zero_mul,add_zero,Real.exp_zero] at h
  simpa only [scalarMoment,taylor,PowerSeries.coeff_mk] using congrArg (fun t : ℝ => t / n.factorial) h.symm

private theorem map_logOf {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →+* B) (P : A⟦X⟧) (h : PowerSeries.constantCoeff P = 1) :
    (PowerSeries.logOf P).map f = PowerSeries.logOf (P.map f) := by
  rw [PowerSeries.logOf_eq,PowerSeries.logOf_eq]
  have hS : PowerSeries.HasSubst (P-1) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [h])
  have hm : (PowerSeries.map f) ((PowerSeries.log A).subst (P-1)) =
      ((PowerSeries.log A).map f).subst ((P-1).map f) :=
    PowerSeries.map_subst (a := (P-1 : A⟦X⟧)) hS (h := f) _
  rw [hm,PowerSeries.map_log,map_sub,map_one]

/-- Exact directional specialization of the **same** formal Appell
logarithm bounded in `CumulantMajorant`: its evaluated bicoefficient is
the ordinary mixed directional derivative of the true log MGF, with
both factorials. This equality holds for every pair of test directions. -/
theorem jointLaw_appell_log_actual
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (F : V ι → ℝ)
    {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    let p := jointLaw μ r y F a
    evalDirections u v (bicoeff (PowerSeries.logOf (1+mixedPolynomialSeries p)) m n) =
      iteratedDeriv n (fun t => iteratedDeriv m (fun s => Real.log (mgfTwo p u v s t)) 0) 0 /
        ((m.factorial : ℝ)*(n.factorial : ℝ)) := by
  intro p
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  let T := 1+mixedPolynomialSeries p
  have hP : PowerSeries.constantCoeff T = 1 := by
    change PowerSeries.constantCoeff (1+mixedPolynomialSeries p) = 1
    rw [map_add,map_one]
    suffices PowerSeries.constantCoeff (mixedPolynomialSeries p) = 0 by rw [this,add_zero]
    apply PowerSeries.ext
    intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change bicoeff (mixedPolynomialSeries p) 0 j = _
    simp [bicoeff,mixedPolynomialSeries]
  have hEq : T.map (PowerSeries.map (evalDirections u v)) = normalizedMomentBiSeries p u v := by
    rw [show T = 1+mixedPolynomialSeries p from rfl,
      mixedPolynomialSeries_evalDirections p (jointLaw_polynomialMoments μ hr y F a hF hL) u v,
      show scalarMoment p u = _ from joint_scalarMoment_left μ F ha hL hr y u v,
      show scalarMoment p v = _ from joint_scalarMoment_right μ F ha hL hr y u v,
      normalizedMomentBiSeries,pairSeries]
    ring
  have hg := jointLaw_logMgf_mixed_coeff μ F ha hF hL hr y u v hm hn
  change bicoeff (PowerSeries.logOf (normalizedMomentBiSeries p u v)) m n = _ at hg
  rw [← hEq,← map_logOf _ T hP] at hg
  simpa only [bicoeff,PowerSeries.coeff_map] using hg

omit [DecidableEq ι] in
private theorem tensorPoly_eval_directions (u v : V ι) (m n : ℕ)
    (A : (Fin m → ι) → (Fin n → ι) → ℝ) :
    evalDirections u v (tensorPoly m n A) =
      ∑ ix, (∏ k, u (ix k))*action A (fun jx => ∏ k, v (jx k)) ix := by
  classical
  unfold tensorPoly action evalDirections
  simp only [map_sum,MvPolynomial.eval_monomial,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let f := Sum.elim (fun i => u i) (fun i => v i)
  change A i j*((Finsupp.mapDomain Sum.inl (wordIndex m i)+Finsupp.mapDomain Sum.inr (wordIndex n j)).prod
    (fun k p => (f k)^p)) = _
  rw [Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add ..),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
  change A i j * ((wordIndex m i).prod (fun k p => (u k)^p) *
    (wordIndex n j).prod (fun k p => (v k)^p)) = _
  rw [wordIndex_prod,wordIndex_prod]
  ring

omit [DecidableEq ι] in
private theorem sqrt_energy_rankOne (u : V ι) (n : ℕ) :
    Real.sqrt (energy fun ix : Fin n → ι => ∏ k, u (ix k)) = ‖u‖^n := by
  apply (Real.sqrt_eq_iff_eq_sq (energy_nonneg _) (by positivity)).mpr
  simp only [energy,← Finset.prod_pow,sum_prod_words_pow (fun i => (u i)^2) n,
    ← EuclideanSpace.real_norm_sq_eq,← pow_mul]
  rw [Nat.mul_comm 2 n]

/-- The true log-MGF mixed derivative has the factorial bound for all
pairs of rank-one tests. The underlying checked formal result already
bounds arbitrary Hilbert--Schmidt tests; this corollary identifies and
bounds the ordinary derivatives on pairs of repeated directions. -/
theorem jointLaw_actual_rankOne_cumulant_bound
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) (m n : ℕ) :
    let p := jointLaw (GibbsCurvature.gibbs F) r y F a
    |iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0| ≤
      ((m+n+1).factorial : ℝ)*‖u‖^(m+1)*‖v‖^(n+1) := by
  intro p
  let μ := GibbsCurvature.gibbs F
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  let K := iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0
  let H := bicoeff (PowerSeries.logOf (1+mixedPolynomialSeries p)) (m+1) (n+1)
  let c : ℝ := ((m+1).factorial : ℝ)*((n+1).factorial : ℝ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have h := jointLaw_appell_log_actual μ F ha hF hL hr y u v
    (show 0<m+1 by omega) (show 0<n+1 by omega)
  change evalDirections u v H = K/c at h
  obtain ⟨A,hpoly,hbound,_⟩ := formal_cumulant_symmetric_split_bound F ha hF hcv hL hZ hr y m n
  change tensorPoly (m+1) (n+1) A = c • H at hpoly
  have he := congrArg (evalDirections u v) hpoly
  rw [show evalDirections u v (c • H) = c*evalDirections u v H by
    simp [evalDirections,MvPolynomial.smul_eq_C_mul], h, mul_comm c, div_mul_cancel₀ _ hc] at he
  rw [tensorPoly_eval_directions] at he
  change |K| ≤ _
  rw [← he]
  exact (hbound (fun i => ∏ k, u (i k)) (fun j => ∏ k, v (j k))).trans_eq
    (by rw [sqrt_energy_rankOne,sqrt_energy_rankOne])

omit [DecidableEq ι] in
private theorem norm_jointForceDirection (w : V ι) : ‖jointForceDirection w‖ = ‖w‖ := by
  have he : ‖jointForceDirection w‖^2 = ‖w‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
    simp [jointForceDirection]
  have h := congrArg Real.sqrt he
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

omit [DecidableEq ι] in
private theorem norm_jointPositionDirection (v : V ι) : ‖jointPositionDirection v‖ = ‖v‖ := by
  have he : ‖jointPositionDirection v‖^2 = ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
    simp [jointPositionDirection]
  have h := congrArg Real.sqrt he
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h

/-- True Appendix A repeated-position directional force estimate.
Uses the exactly normalized `√2` graph and exact degree factorial.
This is the rank-one specialization, not the all-split Fréchet norm. -/
theorem repeated_force_deriv_bound (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y w v : V ι) (n : ℕ) :
    |iteratedDeriv (n+1) (fun t : ℝ => ∫ z, fderiv ℝ F z w
      ∂ColdStartV13.GaussianConvolution.posterior (GibbsCurvature.gibbs F) r (y+t • v)) 0| ≤
      ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^(n+1)*((n+1).factorial : ℝ)*‖w‖*‖v‖^(n+1) := by
  let μ := GibbsCurvature.gibbs F
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  let p := jointLaw μ r y F a
  let U := jointForceDirection w
  let Vv := jointPositionDirection v
  let c : ℝ := (a:ℝ)*(Real.sqrt 2*r)*(Real.sqrt 2/r)^(n+1)
  let K := iteratedDeriv (n+1) (fun t => iteratedDeriv 1 (fun s => Real.log (mgfTwo p U Vv s t)) 0) 0
  let D := bicoeff (PowerSeries.logOf (normalizedMomentBiSeries p U Vv)) 1 (n+1)
  have hs := jointLaw_force_repeated_from_logCoeff μ F ha hF hL hr y w v (show 0<n+1 by omega)
  change _ = c*((n+1).factorial : ℝ)*D at hs
  have hK := jointLaw_logMgf_mixed_coeff μ F ha hF hL hr y U Vv (show 0<(1:ℕ) by decide)
    (show 0<n+1 by omega)
  change D = K/((1:ℕ).factorial*((n+1).factorial : ℝ)) at hK
  rw [Nat.factorial_one,Nat.cast_one,one_mul] at hK
  have hnz : ((n+1).factorial : ℝ) ≠ 0 := by positivity
  rw [hK,mul_assoc,mul_comm ((n+1).factorial : ℝ),div_mul_cancel₀ _ hnz] at hs
  rw [hs,abs_mul,abs_of_nonneg (by dsimp [c]; positivity)]
  have hnorm := jointLaw_actual_rankOne_cumulant_bound F ha hF hcv hL hZ hr y U Vv 0 n
  change |K| ≤ _ at hnorm
  rw [Nat.zero_add,pow_one,norm_jointForceDirection,norm_jointPositionDirection] at hnorm
  exact (mul_le_mul_of_nonneg_left hnorm (by dsimp [c]; positivity)).trans_eq (by dsimp [c]; ring)

end

end ColdStartV13.AppellDirectional
