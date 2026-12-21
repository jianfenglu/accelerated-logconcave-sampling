import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledDataCore

/-!
# Uniform scalar absorption of the original gain/time coefficient

The manuscript's notation O_q(√a) is a uniform absolute polynomial
envelope, not a named numerical coefficient. This lemma consumes the
very same function that appeared in both estimates. It does not define
or replace that function, nor assert either analytic estimate.
-/

namespace ColdStartV13.V0808SameGainTimeAbsorption

open ClockScheduledHstarPrice (Data)

noncomputable section

private theorem sqrtPower {q : ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1)
    {A b : ℕ} (hA : 2*b ≤ A) : Real.sqrt (q^A) ≤ q^b := by
  calc
    Real.sqrt (q^A) ≤ Real.sqrt (q^(2*b)) :=
      Real.sqrt_le_sqrt (pow_le_pow_of_le_one hq hQ hA)
    _ = Real.sqrt ((q^b)^2) := by rw [← pow_mul, Nat.mul_comm b 2]
    _ = q^b := Real.sqrt_sq (pow_nonneg hq b)

/-- Original (a=q^A) and (q≤1/2), with an absolute monomial envelope. -/
theorem monomial {A m k : ℕ} {q D g : ℝ} (hq : 0 < q) (hQ : q ≤ 1/2)
    (hD : 0 ≤ D) (hA : 2*(m+k) ≤ A)
    (hg : g ≤ D*(q⁻¹)^m*Real.sqrt (q^A))
    (hcut : 6*D*33554432 ≤ (2:ℝ)^k) : 6*g ≤ 1/33554432 := by
  have hQone : q ≤ 1 := hQ.trans (by norm_num)
  have hS := sqrtPower hq.le hQone hA
  have hCancel : (q⁻¹)^m*q^m=1 := by
    rw [← mul_pow, inv_mul_cancel₀ hq.ne', one_pow]
  calc
    6*g ≤ 6*(D*(q⁻¹)^m*Real.sqrt (q^A)) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ 6*(D*(q⁻¹)^m*q^(m+k)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS (mul_nonneg hD (pow_nonneg (inv_nonneg.mpr hq.le) m)))
        (by norm_num)
    _ = 6*D*q^k := by
      rw [pow_add]
      calc
        _ = 6*D*((q⁻¹)^m*q^m)*q^k := by ring
        _ = _ := by rw [hCancel, mul_one]
    _ ≤ 6*D*(1/2:ℝ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hQ k) (by positivity)
    _ = 6*D/(2:ℝ)^k := by rw [one_div (2:ℝ), div_eq_mul_inv, inv_pow]
    _ ≤ 1/33554432 := by
      apply (div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) k)).2
      calc
        6*D = (1/33554432:ℝ)*(6*D*33554432) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcut (by norm_num)

/-- The final V01.06/V01.07 scalar port, on the same coefficient and
same admissibility predicate as the original V08.08 estimates. -/
theorem same_coefficient
    (gainTime : ∀ {d : ℕ}, Data d → ℝ)
    (admissible : ∀ {d : ℕ}, Data d → Prop)
    (hEnvelope : ∃ (N₀ m : ℕ) (D : ℝ), 0 ≤ D ∧
      ∀ {d : ℕ} (C : Data d), N₀ ≤ C.A → admissible C →
        gainTime C ≤ D*(C.q⁻¹)^m*Real.sqrt C.a) :
    ∃ N, ∀ {d : ℕ} (C : Data d), N ≤ C.A → admissible C →
      6*gainTime C ≤ 1/33554432 := by
  obtain ⟨N₀,m,D,hD,hEnvelope⟩ := hEnvelope
  obtain ⟨k,hk⟩ := exists_nat_ge (6*D*33554432)
  have hk' : (k:ℝ) ≤ (2:ℝ)^k := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  refine ⟨max N₀ (2*(m+k)),?_⟩
  intro d C hN hAdm
  have hA90 : 90 ≤ C.A := by have := C.hA; omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩ :=
    ComparisonTableBounds.scheduled_row_inputs hA90 C.k16 (s:=C.s) rfl C.cut
  exact monomial hq hQ hD ((le_max_right _ _).trans hN)
    (hEnvelope C ((le_max_left _ _).trans hN) hAdm) (hk.trans hk')

end
end ColdStartV13.V0808SameGainTimeAbsorption

#assert_standard_axioms ColdStartV13.V0808SameGainTimeAbsorption.monomial
#assert_standard_axioms ColdStartV13.V0808SameGainTimeAbsorption.same_coefficient
#print axioms ColdStartV13.V0808SameGainTimeAbsorption.same_coefficient
