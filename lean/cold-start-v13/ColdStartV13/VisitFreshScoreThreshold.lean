import ColdStartV13.VisitFreshAllOrders
namespace ColdStartV13.VisitFreshScoreThreshold
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitFreshAnchoredInterpolation ColdStartV13.VisitFreshSameTapeTaylor
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

def level (T P Q C H N K : ℝ) :=
  4+T+P+Q+C+C*(16+12*P)+4*H^2*P+192*N^2*(1+K)

/-- Only the declared positive prices and the actual squared same-tape
cost are tested: all Gaussian integrals in the absorption lemma have
already been majorized. The exponent 322 is independent of dimension. -/
theorem absorb (γ : Measure F) [IsGaussian γ] (T P Q C H N K G H' cost : ℝ)
    (hT : 0≤T) (hC : 0≤C) (hH : 0≤H) (hK : 0≤K)
    (hG : 0≤G) (hGC : G≤C) (hH' : 0≤H') (hHH : H'≤H)
    (hP : (∫ z : F,(1+‖z‖)^2 ∂γ)≤P) (hQ : (∫ z : F,(1+‖z‖)^14 ∂γ)≤Q)
    (_hc : 0≤cost) :
    let t := level T P Q C H N K
    cost≤t⁻¹^322 →
    let η := t⁻¹^80
    let h := t⁻¹^4
    let B := fourthBudget γ G (logBudget γ G cost η)
    let I := ∫ z : F,(H'*(2+‖z‖))^2 ∂γ
    t≥4 ∧ t≥T ∧ 0<η ∧ 0<h ∧ h≤1 ∧
      64*N^2*(3*(sqrt B+sqrt B*K+h^4*I)/h^2)≤t⁻¹ := by
  intro t hcost η h B I
  have P0 := (integral_nonneg (fun z : F=>sq_nonneg (1+‖z‖))).trans hP
  have Q0 := (integral_nonneg (fun z : F=>pow_nonneg (show 0≤1+‖z‖ by positivity) 14)).trans hQ
  have S0 : 0≤C*(16+12*P) := by positivity
  have U0 : 0≤4*H^2*P := by positivity
  have F0 : 0≤192*N^2*(1+K) := by positivity
  have ht : 4≤t := by dsimp [t,level];linarith
  have htT : T≤t := by dsimp [t,level];linarith
  have ht1 : 1≤t := by linarith
  have ht0 : 0<t := by linarith
  have hi0 := inv_pos.mpr ht0
  have hi1 := inv_le_one_of_one_le₀ ht1
  have hc1 := hcost.trans (pow_le_one₀ hi0.le hi1)
  have hcS : sqrt cost≤t⁻¹^161 := (sqrt_le_iff).2 ⟨by positivity,hcost.trans_eq (by ring)⟩
  have h2 := gaussian_radial_pow γ 2
  have E2 : (∫ z : F,‖z‖^2 ∂γ)≤P := (integral_mono_of_nonneg (ae_of_all _ fun z=>sq_nonneg ‖z‖)
    h2 (ae_of_all _ fun z=>by nlinarith only [norm_nonneg z])).trans hP
  have hsqrt : sqrt (3*(1+4*(∫ z : F,‖z‖^2 ∂γ)+cost))≤16+12*P := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    nlinarith only [E2,hc1,P0,sq_nonneg P]
  have hGe := (mul_le_mul hGC hsqrt (sqrt_nonneg _) hC).trans (show C*(16+12*P)≤t by dsimp [t,level];linarith)
  have hI : I≤4*H^2*P := by
    calc I ≤ ∫ z : F,(4*H^2)*(1+‖z‖)^2 ∂γ := by
           apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (h2.const_mul _)
           filter_upwards with z
           have hz : 2+‖z‖≤2*(1+‖z‖) := by linarith [norm_nonneg z]
           have hbound := pow_le_pow_left₀ (mul_nonneg hH' (by positivity : 0≤2+‖z‖))
             (mul_le_mul hHH hz (by positivity) hH) 2
           exact hbound.trans_eq (by ring)
         _ ≤ _ := by rw [integral_const_mul];gcongr
  refine ⟨ht,htT,pow_pos hi0 _,pow_pos hi0 _,pow_le_one₀ hi0.le hi1,?_⟩
  exact VisitFreshAllOrders.transfer γ G cost t ht hG (hGC.trans (by dsimp [t,level];linarith))
    (hP.trans (by dsimp [t,level];linarith)) (hQ.trans (by dsimp [t,level];linarith)) hGe hcS N I K
    (hI.trans (by dsimp [t,level];linarith)) hK (by dsimp [t,level];linarith)
#print axioms absorb
end
end ColdStartV13.VisitFreshScoreThreshold
