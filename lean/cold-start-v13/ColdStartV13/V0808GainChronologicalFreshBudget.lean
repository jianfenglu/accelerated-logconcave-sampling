import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainTailNumerics
import ColdStartV13.V0808DirectFourthWidth

/-! Pay the genuine dyadic fresh error at the stronger original a*T
rate, not just sqrt(a)*T. The old momentum moment uses Kex; dropping
the factor ξ from T without invoking the dyadic slack would be wrong. -/
namespace ColdStartV13.V0808GainChronologicalFreshBudget
open ColdStartV13.ClockScheduledHstarPrice (Data)
noncomputable section
variable {d : ℕ}

theorem epsilon_scale (C : Data d) {j : ℕ} (hj : j≤1000) :
    C.q⁻¹^j*Precision.ε₀ C.A C.k≤C.a^2 := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hProd : (0:ℝ)≤((C.A:ℝ)-90)*((C.A:ℝ)+82) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hA)) (by positivity)
  have hAreal : (8:ℝ)*(C.A:ℝ)+4000≤(C.A:ℝ)^2 := by nlinarith only [hProd]
  have hA' : 8*C.A+4000≤C.A^2 := by exact_mod_cast hAreal
  have hExp : C.A*2+j≤C.k/4 := by have := C.cut; omega
  have hq : 0<C.q := C.frame.q_pos
  have hq1 : C.q≤1 := by
    have hqhalf := ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut
    exact (hqhalf.2.2.1.trans (by norm_num : (1:ℝ)/2≤1))
  change C.q⁻¹^j*C.q^(C.k/4)≤(C.q^C.A)^2
  rw [inv_pow,mul_comm,←div_eq_mul_inv,div_le_iff₀ (pow_pos hq _),←pow_mul,←pow_add]
  exact pow_le_pow_of_le_one hq.le hq1 hExp

/-- Same native inverse-ξ cutoff as the independent time lane, kept
here on the already verified small DirectFourthWidth donor. -/
theorem xi_floor (C : Data d) : Precision.ε₀ C.A C.k≤Precision.ξ C.A C.k C.κ := by
  obtain ⟨_,hξ,hInv,_,_⟩ := V0808DirectFourthWidth.actual_inputs C
  have hR : 0<(2:ℝ)^C.L := by positivity
  have hε : Precision.ε₀ C.A C.k=((2:ℝ)^C.L)⁻¹ :=
    Precision.ε₀_dyadic (A:=C.A) (s:=C.s) C.k16 rfl
  rw [hε]
  simpa only [inv_inv] using (inv_le_inv₀ hR (inv_pos.mpr hξ)).2 hInv

theorem finish {ε ξ a M I K P F Z : ℝ}
    (hε : 0≤ε) (hξ : ε≤ξ) (ha : 0≤a) (hM : 0≤M) (hI : 0≤I) (hK : 0≤K)
    (_hP : 0≤P) (hF₀ : 0≤F) (hZ₀ : 0≤Z)
    (hF : F≤ε^4) (hZ : Z≤P*K) (hSmall : P*ε≤a^2) :
    let T := M+I+ξ*K+ε^2
    √F*√Z≤a*T := by
  intro T
  have hκ : ε*K≤T := by
    have h := mul_le_mul_of_nonneg_right hξ hK
    dsimp [T]
    nlinarith only [h,hM,hI,sq_nonneg ε]
  have hεT : ε^2≤T := by
    have h₀ : 0≤ξ*K := mul_nonneg (hε.trans hξ) hK
    dsimp [T]
    linarith only [h₀,hM,hI]
  have hT : 0≤T := (sq_nonneg ε).trans hεT
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg ha hT)
  rw [mul_pow,mul_pow,Real.sq_sqrt hF₀,Real.sq_sqrt hZ₀]
  calc
    F*Z≤ε^4*(P*K) := mul_le_mul hF hZ hZ₀ (by positivity)
    _=(P*ε)*(ε^2*(ε*K)) := by ring
    _≤a^2*T^2 := by
      rw [pow_two T]
      exact mul_le_mul hSmall (mul_le_mul hεT hκ (mul_nonneg hε hK) hT)
        (mul_nonneg (sq_nonneg ε) (mul_nonneg hε hK)) (sq_nonneg a)

theorem finish_four {ε ξ a M I K P F Z : ℝ}
    (hε : 0≤ε) (hξ : ε≤ξ) (ha : 0≤a) (hM : 0≤M) (hI : 0≤I) (hK : 0≤K)
    (_hP : 0≤P) (hF₀ : 0≤F) (hZ₀ : 0≤Z)
    (hF : F≤4*ε^4) (hZ : Z≤P*K) (hSmall : (4*P)*ε≤a^2) :
    let T := M+I+ξ*K+ε^2
    √F*√Z≤a*T := by
  intro T
  have hκ : ε*K≤T := by
    have h := mul_le_mul_of_nonneg_right hξ hK
    dsimp [T]
    nlinarith only [h,hM,hI,sq_nonneg ε]
  have hεT : ε^2≤T := by
    have h₀ : 0≤ξ*K := mul_nonneg (hε.trans hξ) hK
    dsimp [T]
    linarith only [h₀,hM,hI]
  have hT : 0≤T := (sq_nonneg ε).trans hεT
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg ha hT)
  rw [mul_pow,mul_pow,Real.sq_sqrt hF₀,Real.sq_sqrt hZ₀]
  calc
    F*Z≤(4*ε^4)*(P*K) := mul_le_mul hF hZ hZ₀ (by positivity)
    _=((4*P)*ε)*(ε^2*(ε*K)) := by ring
    _≤a^2*T^2 := by
      rw [pow_two T]
      exact mul_le_mul hSmall (mul_le_mul hεT hκ (mul_nonneg hε hK) hT)
        (mul_nonneg (sq_nonneg ε) (mul_nonneg hε hK)) (sq_nonneg a)

end
end ColdStartV13.V0808GainChronologicalFreshBudget
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshBudget.epsilon_scale
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshBudget.xi_floor
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshBudget.finish
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshBudget.finish_four
#print axioms ColdStartV13.V0808GainChronologicalFreshBudget.finish_four
