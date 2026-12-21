import ColdStartV13.VisitAdjointPrimitiveCostCaps
import ColdStartV13.PolynomialMoment

namespace ColdStartV13.VisitAdjointCostIntegrability
open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitAdjointPrimitiveCostCaps (raw_source_cost_caps)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.PolynomialMoment (integrable_of_growth)
noncomputable section
variable {I E K Ω : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem source_cost_integrability_of_growth (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (e : OrthonormalBasis I ℝ E) (T H M : Ω → E →L[ℝ] E)
    (J : Ω → E →L[ℝ] (E →L[ℝ] E)) (N : Ω → E →L[ℝ] (K →L[ℝ] E))
    (u : Ω → E) (n : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hGrowth : ∀ z,
      let b := C*(1+‖z‖)^n
      ‖T z‖ ≤ b ∧ ‖H z‖ ≤ b ∧ ‖M z‖ ≤ b ∧ ‖J z‖ ≤ b ∧ ‖N z‖ ≤ b ∧ ‖u z‖ ≤ b) :
    let F := fun z => hsSq e (T z)
    let G := fun z => hsSq e ((H z).comp (T z))
    let HN := fun z => hsSq e ((M z).comp (T z))
    let P := fun z => ∑ i, hsSq e (J z (e i))
    let Q := fun z => ∑ i, hsSq e ((N z (e i)).adjoint.comp (T z))
    let U := fun z => ‖T z‖^2*‖u z‖^2
    Measurable F → Measurable G → Measurable HN → Measurable P → Measurable Q → Measurable U →
    Integrable F μ ∧ Integrable G μ ∧ Integrable HN μ ∧ Integrable P μ ∧ Integrable Q μ ∧ Integrable U μ := by
  intro F G HN P Q U hF hG hHN hP hQ hU
  have hC' : 0 ≤ C := by linarith
  let d := (Fintype.card I:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let cap := fun z : Ω => (1+d+d^2)*(C*(1+‖z‖)^n)^4
  have hCap z :
      ‖F z‖ ≤ cap z ∧ ‖G z‖ ≤ cap z ∧ ‖HN z‖ ≤ cap z ∧
        ‖P z‖ ≤ cap z ∧ ‖Q z‖ ≤ cap z ∧ ‖U z‖ ≤ cap z := by
    let b := C*(1+‖z‖)^n
    have hPow : 1 ≤ (1+‖z‖)^n := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have hb : 1 ≤ b := (one_mul (1:ℝ)).symm.le.trans (mul_le_mul hC hPow (by norm_num) hC')
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hGrowth z
    obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩ := raw_source_cost_caps e (T z) (H z) (M z) (J z) (N z) (u z)
      hb h₀ h₁ h₂ h₃ h₄ h₅
    have h₁cap : d*b^4 ≤ cap z := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (by positivity)
    have h₂cap : d^2*b^4 ≤ cap z := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h₃cap : b^4 ≤ cap z := by
      unfold cap
      exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg d])
    have hP₀ : 0 ≤ P z := sum_nonneg fun _ _ => hs_nonneg _ _
    have hQ₀ : 0 ≤ Q z := sum_nonneg fun _ _ => hs_nonneg _ _
    have hU₀ : 0 ≤ U z := by unfold U; positivity
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [Real.norm_of_nonneg (hs_nonneg _ _)]; exact g₀.trans h₁cap
    · rw [Real.norm_of_nonneg (hs_nonneg _ _)]; exact g₁.trans h₁cap
    · rw [Real.norm_of_nonneg (hs_nonneg _ _)]; exact g₂.trans h₁cap
    · rw [Real.norm_of_nonneg hP₀]; exact g₃.trans h₂cap
    · rw [Real.norm_of_nonneg hQ₀]; exact g₄.trans h₂cap
    · rw [Real.norm_of_nonneg hU₀]; exact g₅.trans h₃cap
  have hh (G' : Ω → ℝ) (hM' : Measurable G') (hG' : ∀ z, ‖G' z‖ ≤ cap z) : Integrable G' μ := by
    apply integrable_of_growth hμ hM'.aestronglyMeasurable (C:=(1+d+d^2)*C^4) (n*4)
    exact ae_of_all _ fun z => (hG' z).trans_eq (by unfold cap; rw [mul_pow, ← pow_mul]; ring)
  exact ⟨hh F hF (fun z => (hCap z).1), hh G hG (fun z => (hCap z).2.1),
    hh HN hHN (fun z => (hCap z).2.2.1), hh P hP (fun z => (hCap z).2.2.2.1),
    hh Q hQ (fun z => (hCap z).2.2.2.2.1), hh U hU (fun z => (hCap z).2.2.2.2.2)⟩

end
end ColdStartV13.VisitAdjointCostIntegrability

