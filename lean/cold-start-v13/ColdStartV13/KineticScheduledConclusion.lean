import ColdStartV13.KineticExpectation
import ColdStartV13.KineticSchedule

/-! Source v13 time/count parameters composed with conditional drift. -/
namespace ColdStartV13.KineticScheduledConclusion
open MeasureTheory Filter
open ColdStartV13.KineticExpectation ColdStartV13.KineticSchedule ColdStartV13.KineticTerminal
open scoped MeasureTheory
noncomputable section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- The actual v13 exponent and time count, without a separate cutoff
assumption on ε₀ or a recurrence on unconditional means. The initial
energy and pointwise conditional comparison remain explicit inputs. -/
theorem scheduled_mean_kl (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ→MeasurableSpace Ω} (hm : ∀ n, m n ≤ m₀)
    (V H : ℕ→Ω→ℝ) (hV : ∀ n, Integrable (V n) μ) (hH : ∀ n, Integrable (H n) μ)
    {ξ C₀ dL α L mcurv : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hC : 0 ≤ C₀)
    (hα : 262144 ≤ α) (hL : 1 ≤ L) (hmcurv : 0 < mcurv) (hm₁ : mcurv ≤ 1) (hdL : 0 ≤ dL)
    (hTinyL : 2*Real.log (4*(C₀+262144)) ≤ L*Real.log 2)
    (hG : (Nat.ceil (α*L/ξ):ℝ)+Real.sqrt (dL/mcurv) ≤ ((2:ℝ)^(-L))^(-(1:ℝ)/16))
    (hVpos : 0 ≤ᵐ[μ] V 0) (hV₀ : (∫ x, V 0 x ∂μ) ≤ C₀*dL)
    (hstep : ∀ n, μ[V (n+1) | m n] ≤ᵐ[μ]
      fun x => (1-ξ/131072)*V n x+2*((2:ℝ)^(-L))^2)
    (hcompare : ∀ n, H n ≤ᵐ[μ] fun x => 8*V n x) :
    ((2:ℝ)^(-L))^2 ≤ ξ/524288 ∧
      (∫ x, H (Nat.ceil (α*L/ξ)) x ∂μ) ≤ 2*(2:ℝ)^(-L) := by
  let ε := (2:ℝ)^(-L)
  let N := Nat.ceil (α*L/ξ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hd := ceil_schedule (A:=α) (L:=L) hξ
  have hαL : 1 ≤ α*L := by
    linarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ α by linarith),hα]
  have hN := scheduled_cutoff hα (show 0 ≤ L by linarith) (ε:=ε) rfl hd
  obtain ⟨hD,hInv⟩ := smallGrowth_terminal hmcurv hm₁ hdL hξ hε hαL hd hG
  have hT := scheduled_tiny hC (ε:=ε) rfl hTinyL
  exact ⟨kinetic_step_smallness hξ hε hε₁ hC hInv hT,
    terminal_mean_kl μ hm V H hV hH hξ hξ₁ hε hε₁ hC hVpos hV₀ hstep hcompare hN hD hInv hT⟩

end
end ColdStartV13.KineticScheduledConclusion
