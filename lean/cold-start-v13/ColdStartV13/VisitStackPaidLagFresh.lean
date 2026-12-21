import ColdStartV13.VisitStackPaidRiesz
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ColdStartV13.VisitStackPaidLagFresh
open MeasureTheory ContinuousLinearMap InnerProductSpace Finset
open ColdStartV13.VisitStackPaidRiesz
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A direct norm consumer for all three radius-paid coordinates,
without presuming the product max norm is a Hilbert norm. -/
theorem component {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (g : (X×(X×X))→L[ℝ]ℝ) (i : Option Bool) :
    ‖pairPaid r g i‖≤r⁻¹*‖g‖ := by
  have hCap (J : X→L[ℝ](X×(X×X))) (hJ : ∀v,‖J v‖≤‖v‖) :
      ‖g.comp J‖≤‖g‖ := by
    apply (g.opNorm_comp_le J).trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (opNorm_le_bound J zero_le_one (fun v=>by simpa only [one_mul] using hJ v)) (norm_nonneg g)
  cases i with
  | none =>
    rw [pairPaid, (toDual ℝ X).symm.norm_map]
    have h₀ := hCap (ContinuousLinearMap.inl ℝ X (X×X)) (fun v=>by
      change ‖(v,(0:X×X))‖≤‖v‖
      simp [Prod.norm_def])
    exact h₀.trans (le_mul_of_one_le_left (norm_nonneg g) ((one_le_inv₀ hr).2 hr1))
  | some b =>
    let J := (ContinuousLinearMap.inr ℝ X (X×X)).comp
      (if b then ContinuousLinearMap.inr ℝ X X else ContinuousLinearMap.inl ℝ X X)
    change ‖r⁻¹ • (toDual ℝ X).symm (g.comp J)‖≤_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le), (toDual ℝ X).symm.norm_map]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
    apply hCap
    cases b with
    | false =>
      intro v
      change ‖((0:X),(v,0))‖≤‖v‖
      simp [Prod.norm_def]
    | true =>
      intro v
      change ‖((0:X),(0,v))‖≤‖v‖
      simp [Prod.norm_def]

theorem square_sum {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (g : (X×(X×X))→L[ℝ]ℝ) :
    (∑i : Option Bool,‖pairPaid r g i‖^2)≤3*(r⁻¹)^2*‖g‖^2 := by
  calc
    _ ≤ ∑ _ : Option Bool,(r⁻¹*‖g‖)^2 := Finset.sum_le_sum
      (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (component hr hr1 g i) 2)
    _ = _ := by simp [mul_pow]; ring

theorem pairPaid_continuous (r : ℝ) (i : Option Bool) :
    Continuous (fun g : (X×(X×X))→L[ℝ]ℝ=>pairPaid r g i) := by
  have h (J : X→L[ℝ](X×(X×X))) :
      Continuous (fun g : (X×(X×X))→L[ℝ]ℝ=>(toDual ℝ X).symm (g.comp J)) :=
    (toDual ℝ X).symm.continuous.comp ((ContinuousLinearMap.compL ℝ X (X×(X×X)) ℝ).flip J).continuous
  cases i with
  | none => exact h _
  | some b => exact (h _).const_smul _

/-- Conditional only on the fresh one-row source bound: the exact
packed covector automatically retains the center/W/G price. -/
theorem integrated {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω)
    {r τ : ℝ} (hr : 0<r) (hr1 : r≤1)
    (g : Ω→((X×(X×X))→L[ℝ]ℝ))
    (hG : Integrable (fun z=>‖g z‖^2) γ)
    (hStep : ∀i : Option Bool,AEStronglyMeasurable (fun z=>‖pairPaid r (g z) i‖^2) γ)
    (hR : (∫ z,‖g z‖^2 ∂γ)≤τ) :
    (∫ z,∑i : Option Bool,‖pairPaid r (g z) i‖^2 ∂γ)≤3*(r⁻¹)^2*τ := by
  have h₀ : 0≤3*(r⁻¹)^2 := by positivity
  have hE : AEStronglyMeasurable (fun z=>∑i : Option Bool,‖pairPaid r (g z) i‖^2) γ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _=>hStep i)
  have hI := (hG.const_mul (3*(r⁻¹)^2)).mono' hE
    (Filter.Eventually.of_forall fun z=>by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _)]
      exact square_sum hr hr1 (g z))
  exact (integral_mono hI (hG.const_mul (3*(r⁻¹)^2)) fun z=>square_sum hr hr1 (g z)).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hR h₀)
end
end ColdStartV13.VisitStackPaidLagFresh
#print axioms ColdStartV13.VisitStackPaidLagFresh.square_sum
#print axioms ColdStartV13.VisitStackPaidLagFresh.integrated
