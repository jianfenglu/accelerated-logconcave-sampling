import ColdStartV13.VisitGeneralGainFacts
import ColdStartV13.VisitPositionClockMarker
namespace ColdStartV13.VisitGeneralHWindow
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitRetainedDerivativeBudget
open ColdStartV13.VisitDerivativeWindowBudget ColdStartV13.VisitDerivativeBump ColdStartV13.VisitPositionBesselMark
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I
local notation "Mark" => I ⊕ (I×I)
def wd (g : ℝ → A → S → ℝ) (t : ℝ→ℝ) (p : ℝ) (k : A×I) (y : S) : ℝ :=
  ∫ z, readDerivative (g p) k.1 k.2 (retainedRead (t p) (y,z)) ∂Γ

set_option maxHeartbeats 230000 in
theorem retained_shifted_window_budget (ν : Measure S) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hMass : ρ.real univ ≤ 1)
    (t : ℝ→ℝ) {a Z : ℝ} (hTime : ∀p∈Icc a (a+1), 0<t p ∧ (√(1-exp (-2*t p)))⁻¹^2≤Z)
    (hp : ∀ᵐ p ∂ρ, p ∈ Icc a (a+1))
    (g : ℝ → A → S → ℝ)
    (hG : ∀ᵐ p ∂ρ, (∀ j, StronglyMeasurable (g p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => g p j (x,o)))
    (hNorm : ∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p)))
    (hD : ∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ))
    (hKernel : ∀ k : A×I, MemLp
      (fun q : ℝ×S => wd g t q.1 k q.2) 2 (ρ.prod ν))
    (hInt : Integrable (fun p => ∫ o, ∑ j, (g p j o)^2
      ∂retainedLower ν (t p)) ρ) :
    (∫ y, ∑ k : A×I, (∫ p, wd g t p k y ∂ρ)^2 ∂ν) ≤
      Z*(∫ p, ∫ o, ∑ j, (g p j o)^2 ∂retainedLower ν (t p) ∂ρ) := by
  have hW := (coordinate_window_jensen ν ρ hMass (fun k p => wd g t p k) hKernel).2
  have hJoint : Integrable (fun q : ℝ×S => ∑ k : A×I, (wd g t q.1 k q.2)^2)
      (ρ.prod ν) := integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq (hKernel k).aestronglyMeasurable).mp (hKernel k)
  refine hW.trans ?_
  rw [←integral_const_mul]
  apply integral_mono_ae hJoint.integral_prod_left (hInt.const_mul _)
  filter_upwards [hp,hG,hNorm,hD] with p hps hGs hNs hDs
  have hh := retained_ou_derivative_budget ν (hTime p hps).1 (g p) hGs.1 hGs.2 hNs hDs
  have hval : 0≤∫o, ∑ j,(g p j o)^2 ∂retainedLower ν (t p) := integral_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  simpa only [wd,Fintype.sum_prod_type] using hh.trans (mul_le_mul_of_nonneg_right (hTime p hps).2 hval)

theorem selected_cost (ν : Measure S) [IsProbabilityMeasure ν]
    (t : ℝ→ℝ) {a Z : ℝ} (hTime : ∀p∈Icc a (a+1), 0<t p ∧ (√(1-exp (-2*t p)))⁻¹^2≤Z)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (g : ℝ → A → S → ℝ)
    (hG : ∀ᵐ p ∂bumpLaw a χ, (∀ j, StronglyMeasurable (g p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => g p j (x,o)))
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ))
    (hKernel : ∀ k : A×I, MemLp
      (fun q : ℝ×S => wd g t q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ∑ j, (g p j o)^2
      ∂retainedLower ν (t p)) (bumpLaw a χ)) :
    (∫ y, ∑ k : A×I, (∫ p in Icc a (a+1), χ p*wd g t p k y)^2 ∂ν) ≤
      Z*(∫ p in Icc a (a+1),
        χ p*(∫ o, ∑ j, (g p j o)^2 ∂retainedLower ν (t p))) := by
  obtain ⟨hF,hMass⟩ := bumpLaw_subprobability a χ fun p => (hχ p).2
  let : IsFiniteMeasure (bumpLaw a χ) := hF
  have hp := bumpLaw_supported a χ
  have h := retained_shifted_window_budget ν (bumpLaw a χ) hMass t hTime hp g hG hNorm hD hKernel hInt
  have he (k : ℝ → ℝ) := bumpLaw_integral a χ k hχM fun p => (hχ p).1
  simpa only [he] using h

theorem selected_marks (ν : Measure S) [IsProbabilityMeasure ν]
    (t : ℝ→ℝ) {a Z : ℝ} (hTime : ∀p∈Icc a (a+1), 0<t p ∧ (√(1-exp (-2*t p)))⁻¹^2≤Z)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I) (hM : Continuous M)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2
      (retainedLower ν (t p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (ν.prod Γ))
    (hKernel : ∀ k : Mark×I, MemLp
      (fun q : ℝ×S => wd (marks M w) t q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
      ∂retainedLower ν (t p)) (bumpLaw a χ)) :
    (∫ y, ∑ k : Mark×I, (∫ p in Icc a (a+1), χ p*wd (marks M w) t p k y)^2 ∂ν) ≤
      Z*(∫ p in Icc a (a+1),
        χ p*(∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
          ∂retainedLower ν (t p))) := by
  have hG : ∀ᵐ p ∂bumpLaw a χ, (∀ j, StronglyMeasurable (marks M w p j)) ∧
      ∀ j x, ContDiff ℝ 1 (fun o => marks M w p j (x,o)) := by
    filter_upwards [hw] with p hp
    exact ⟨fun j => (mark_spatial_continuous M w hM p hp j).stronglyMeasurable,
      mark_momentum_smooth M w p hp⟩
  simpa only [mark_energy] using selected_cost ν t hTime χ hχM hχ
    (marks M w) hG hNorm hD hKernel (by simpa only [mark_energy] using hInt)

end
end ColdStartV13.VisitGeneralHWindow
#print axioms ColdStartV13.VisitGeneralHWindow.selected_marks
