import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808SameGainTimeAbsorption

/-! The same scalar is fed to the gain path, full-tree anchor, time rate,
and eventual (6eta) absorption. No analytic estimate is asserted here. -/
namespace ColdStartV13.V0808GainTimeSharedCoefficient
open ColdStartV13.ClockScheduledHstarPrice (Data)
noncomputable section

def shared (gain time : ℝ) : ℝ := max 0 (max gain time)

theorem gain_le (gain time : ℝ) : gain≤shared gain time :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem time_le (gain time : ℝ) : time≤shared gain time :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem nonneg (gain time : ℝ) : 0≤shared gain time := le_max_left _ _

def QEnvelope (g : ∀ {d : ℕ}, Data d→ℝ) (ok : ∀ {d : ℕ}, Data d→Prop) : Prop :=
  ∃ (N m : ℕ) (D : ℝ), 0≤D ∧
    ∀ {d : ℕ} (C : Data d), N≤C.A → ok C → g C≤D*(C.q⁻¹)^m*Real.sqrt C.a

/-- With the real gain and time producers, absorb their one common
coefficient, not a separately chosen scalar. -/
theorem small (g t : ∀ {d : ℕ}, Data d→ℝ) (ok : ∀ {d : ℕ}, Data d→Prop)
    (hg : QEnvelope g ok) (ht : QEnvelope t ok) :
    ∃ N, ∀ {d : ℕ} (C : Data d), N≤C.A → ok C →
      6*shared (g C) (t C)≤1/33554432 := by
  obtain ⟨N₁,m₁,D₁,hD₁,H₁⟩ := hg
  obtain ⟨N₂,m₂,D₂,hD₂,H₂⟩ := ht
  refine V0808SameGainTimeAbsorption.same_coefficient (fun C=>shared (g C) (t C)) ok
    ⟨max N₁ N₂,max m₁ m₂,D₁+D₂,add_nonneg hD₁ hD₂,?_⟩
  intro d C hA hC
  have hA90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩ :=
    ComparisonTableBounds.scheduled_row_inputs hA90 C.k16 (s:=C.s) rfl C.cut
  have hQ' : 1≤C.q⁻¹ := by
    have hle := (inv_le_inv₀ (by norm_num : 0<(1:ℝ)) hq).2 (hQ.trans (by norm_num))
    simpa only [ClockScheduledHstarPrice.Data.q, inv_one] using hle
  have hp₁ : C.q⁻¹^m₁≤C.q⁻¹^(max m₁ m₂) := pow_le_pow_right₀ hQ' (le_max_left _ _)
  have hp₂ : C.q⁻¹^m₂≤C.q⁻¹^(max m₁ m₂) := pow_le_pow_right₀ hQ' (le_max_right _ _)
  have hBound {D : ℝ} {m : ℕ} (hSD : D≤D₁+D₂)
      (hp : C.q⁻¹^m≤C.q⁻¹^(max m₁ m₂)) :
      D*C.q⁻¹^m*Real.sqrt C.a≤(D₁+D₂)*C.q⁻¹^(max m₁ m₂)*Real.sqrt C.a :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hSD hp (pow_nonneg (zero_le_one.trans hQ') _) (add_nonneg hD₁ hD₂))
      (Real.sqrt_nonneg _)
  unfold shared
  apply max_le
  · exact mul_nonneg (mul_nonneg (add_nonneg hD₁ hD₂) (pow_nonneg (zero_le_one.trans hQ') _))
      (Real.sqrt_nonneg _)
  · exact max_le ((H₁ C ((le_max_left _ _).trans hA) hC).trans
      (hBound (le_add_of_nonneg_right hD₂) hp₁))
      ((H₂ C ((le_max_right _ _).trans hA) hC).trans
        (hBound (le_add_of_nonneg_left hD₁) hp₂))

/-- An original angular allowance at most one quarter and the very same
small coefficient give both scalar hypotheses of the fixed path receiver. -/
theorem path_conditions {g t θ : ℝ} (hθ : θ≤1/4)
    (hSmall : 6*shared g t≤1/33554432) :
    0≤shared g t ∧ 3*shared g t≤1/4 ∧ θ+3*shared g t≤1/2 := by
  have hThree : 3*shared g t≤1/4 := by linarith only [hSmall]
  exact ⟨nonneg _ _,hThree,by linarith only [hThree,hθ]⟩

end
end ColdStartV13.V0808GainTimeSharedCoefficient

#assert_standard_axioms ColdStartV13.V0808GainTimeSharedCoefficient.small
#assert_standard_axioms ColdStartV13.V0808GainTimeSharedCoefficient.path_conditions
#print axioms ColdStartV13.V0808GainTimeSharedCoefficient.small
#print axioms ColdStartV13.V0808GainTimeSharedCoefficient.path_conditions
