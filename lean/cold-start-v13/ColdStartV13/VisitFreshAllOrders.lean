import ColdStartV13.VisitFreshMomentPrices
open ColdStartV13.VisitFreshSameTapeTaylor
open MeasureTheory Real
namespace ColdStartV13.VisitFreshAllOrders
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]

/-- Precision transfer for the literal budgets of both fresh score theorems.
Price all geometric and fixed-moment factors by t>=4 (which may also be any
desired inverse accuracy); then squared fit 4D <= t^-322 suffices for score
energy <= t^-1, with an explicit smoothing and Taylor scale. -/
theorem transfer (γ : Measure F) (C cost t : ℝ) (ht : 4≤t) (hC : 0≤C) (hCt : C≤t)
    (h2 : (∫ z : F,(1+‖z‖)^2 ∂γ)≤t) (h14 : (∫ z : F,(1+‖z‖)^14 ∂γ)≤t)
    (hG : C*sqrt (3*(1+4*(∫ z : F, ‖z‖^2 ∂γ)+cost))≤t) (hcost : sqrt cost ≤ t⁻¹^161)
    (N I K : ℝ) (hI : I≤t) (hK : 0≤K) (hFee : 192*N^2*(1+K)≤t) :
    let η := t⁻¹^80
    let h := t⁻¹^4
    let B := fourthBudget γ C (logBudget γ C cost η)
    64*N^2*(3*(sqrt B+sqrt B*K+h^4*I)/h^2) ≤ t⁻¹ := by
  intro η h B
  have ht1 : 1≤t := by linarith
  have ht0 : 0<t := by linarith
  have hi : 0<t⁻¹ := inv_pos.mpr ht0
  have hi1 : t⁻¹≤1 := inv_le_one_of_one_le₀ ht1
  have hη : 0<η := pow_pos hi _
  have hη1 : η≤1 := pow_le_one₀ hi.le hi1
  have ht2 : 3≤t^2 := by nlinarith [sq_nonneg (t-2)]
  have h2n : 0≤∫ z : F,(1+‖z‖)^2 ∂γ := integral_nonneg (fun _=>sq_nonneg _)
  have h14n : 0≤∫ z : F,(1+‖z‖)^14 ∂γ := integral_nonneg (fun z=>by positivity)
  have hE : C*sqrt (3*(1+4*(∫ z : F, ‖z‖^2 ∂γ)+cost))*sqrt cost ≤ t⁻¹^160 := by
    calc _ ≤ t*t⁻¹^161 := mul_le_mul hG hcost (sqrt_nonneg _) ht0.le
         _ = _ := by field_simp
  let L := logBudget γ C cost η
  have hL : L ≤ t⁻¹^78 := by
    apply (div_le_iff₀ hη).2
    calc _ ≤ η^2+2*t⁻¹^160 := by
               gcongr
               · linarith
         _ = 3*t⁻¹^160 := by dsimp [η];ring
         _ ≤ t^2*t⁻¹^160 := mul_le_mul_of_nonneg_right ht2 (by positivity)
         _ = _ := by dsimp [η];field_simp
  have hL0 : 0≤L := by dsimp [L,logBudget]; positivity
  have hL1 : L≤1 := hL.trans (pow_le_one₀ hi.le hi1)
  have hsL : sqrt L≤t⁻¹^39 := by
    apply (sqrt_le_iff).2
    exact ⟨by positivity,hL.trans_eq (by ring)⟩
  let P := L+C*(∫ z : F,(1+‖z‖)^2 ∂γ)+C
  have hP0 : 0≤P := by dsimp [P];positivity
  have hP : P≤t^4 := by
    calc _ ≤ 1+t*t+t := by dsimp [P];gcongr
         _ ≤ t^4 := by nlinarith [sq_nonneg (t^2-2),sq_nonneg (t-2),mul_nonneg (by linarith : 0≤t-1) (by linarith : 0≤t-1)]
  have hRad : sqrt (P^7*(∫ z : F,(1+‖z‖)^14 ∂γ))≤t^15 := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    calc _ ≤ (t^4)^7*t := mul_le_mul (pow_le_pow_left₀ hP0 hP 7) h14 h14n (by positivity)
         _ ≤ (t^15)^2 := by
           calc _ = t^29 := by ring
                _ ≤ t^30 := pow_le_pow_right₀ ht1 (by decide)
                _ = _ := by ring
  have hB : B≤t⁻¹^24 := by
    change sqrt L * sqrt (P^7*(∫ z : F,(1+‖z‖)^14 ∂γ))≤_
    calc _ ≤ t⁻¹^39*t^15 := mul_le_mul hsL hRad (sqrt_nonneg _) (by positivity)
         _ = _ := by field_simp
  have hsB : sqrt B≤t⁻¹^12 := by
    apply (sqrt_le_iff).2
    exact ⟨by positivity,hB.trans_eq (by ring)⟩
  have hFee' : 192*N^2≤t := by
    apply le_trans ?_ hFee
    nlinarith [mul_nonneg (sq_nonneg N) hK]
  have hnum : 192*N^2*(sqrt B+sqrt B*K+h^4*I) ≤ t⁻¹^11+t⁻¹^14 := by
    calc _ = (192*N^2*(1+K))*sqrt B + (192*N^2)*I*h^4 := by ring
         _ ≤ t*t⁻¹^12 + t^2*h^4 := by
           apply add_le_add
           · exact mul_le_mul hFee hsB (sqrt_nonneg _) ht0.le
           · apply mul_le_mul_of_nonneg_right _ (by positivity)
             calc 192*N^2*I ≤ 192*N^2*t := mul_le_mul_of_nonneg_left hI (by positivity)
                  _ ≤ t*t := mul_le_mul_of_nonneg_right hFee' ht0.le
                  _ = _ := by ring
         _ = _ := by dsimp [h];field_simp
  have hsmall : t⁻¹^11+t⁻¹^14 ≤ t⁻¹*h^2 := by
    have h14le : t⁻¹^14 ≤ t⁻¹^11 := pow_le_pow_of_le_one hi.le hi1 (by decide)
    calc _ ≤ 2*t⁻¹^11 := by linarith
         _ ≤ t^2*t⁻¹^11 := mul_le_mul_of_nonneg_right (by linarith : 2≤t^2) (by positivity)
         _ = _ := by dsimp [h];field_simp
  have hh : 0<h := pow_pos hi _
  calc _ = 192*N^2*(sqrt B+sqrt B*K+h^4*I)/h^2 := by ring
       _ ≤ t⁻¹ := (div_le_iff₀ (sq_pos_of_pos hh)).2 (hnum.trans hsmall)
#print axioms transfer
end
end ColdStartV13.VisitFreshAllOrders
