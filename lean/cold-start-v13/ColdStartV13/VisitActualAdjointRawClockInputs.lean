import ColdStartV13.VisitClockPositionEnvelope
import ColdStartV13.VisitAdjointMomentumJet
import ColdStartV13.VisitAdjointSourceClockGrowth

namespace ColdStartV13.VisitActualAdjointRawClockInputs

open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitClockPositionEnvelope (clock_position_envelope_of_polynomial)
open ColdStartV13.VisitAdjointMomentumJet (source_selectedBlock_C2)
open ColdStartV13.VisitAdjointSourceClockGrowth (actual_source_clock_polynomial)
open scoped ContDiff Topology
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
theorem primitive_score_produces_actual_clock_inputs (w : ℝ → S → X)
    {c a v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hW : ∀ p, ContDiff ℝ 3 (w p))
    (hD1 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (hD2 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (hD3 : StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2))
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ p ∈ Icc a (a+1), ∀ y : S,
      ‖fderiv ℝ (w p) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) y‖ ≤ C*(1+‖y‖)^n) :
    let T := fun o => selectedBlock w c a v χ o
    let M := (bumpLaw a χ).real univ * (∫ z : X, (1+‖z‖)^n ∂Γ)
    (∀ o, ContDiff ℝ 2 (T o)) ∧
    (∀ y : S, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1) ∧
    (∀ y : S,
      ‖T y.2 y.1‖ ≤ (C*M)*(1+‖y‖)^n ∧
      ‖fderiv ℝ (T y.2) y.1‖ ≤ (C*M)*(1+‖y‖)^n) := by
  intro T M
  have hW₂ : ∀ p, ContDiff ℝ 2 (w p) := fun p => (hW p).of_le (by norm_num)
  let G (x : X) := C*(2+‖x‖)^n
  have hG (x : X) : 0 ≤ G x := by unfold G; positivity
  have hLocal (x y : X) (hy : y ∈ Metric.ball x 1) (z : X) :
      C*(1+‖(y,z)‖)^n ≤ G x * (1+‖z‖)^n := by
    have hy₀ := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at hy₀
    have hyA : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-x) x
    have hy₁ : ‖y‖ ≤ 1+‖x‖ := by linarith
    have hyz : ‖(y,z)‖ ≤ (1+‖x‖)+‖z‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hy₁.trans (le_add_of_nonneg_right (norm_nonneg _)),
        le_add_of_nonneg_left (by positivity)⟩
    have hh : 1+‖(y,z)‖ ≤ (2+‖x‖)*(1+‖z‖) := by
      nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg z),norm_nonneg z]
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖(y,z)‖) hh n
    unfold G
    rw [mul_pow] at hP
    exact (mul_le_mul_of_nonneg_left hP hC).trans_eq (by ring)
  have hEnv (y : S) : positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1 := by
    refine clock_position_envelope_of_polynomial w hc₀ hc₁ ha hv χ hχ₁ (fun p _ => hW₂ p)
      hD1.measurable hD2.measurable y.1 y.2
      (s:=Metric.ball y.1 1) (Metric.ball_mem_nhds _ zero_lt_one) (hG y.1) n ?_
    intro z hz p hp o
    obtain ⟨h₁,h₂,_⟩ := hGrow p hp (z,o)
    exact ⟨h₁.trans (hLocal y.1 z hz o), h₂.trans (hLocal y.1 z hz o)⟩
  refine ⟨?_,hEnv, actual_source_clock_polynomial w hc₀ hc₁ ha hv χ hχ₁
    (fun p _ => hW₂ p) hEnv n hC (fun p hp y => ⟨(hGrow p hp y).1,(hGrow p hp y).2.1⟩)⟩
  intro o
  refine source_selectedBlock_C2 χ o w hc₀ hc₁ ha hv hχm hχ₀ hχ₁ hW hD1 hD2 hD3 ?_
  intro x
  refine ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,G x,n,hG x,?_⟩
  intro p hp y hy z
  obtain ⟨h₁,h₂,h₃⟩ := hGrow p hp (y,z)
  exact ⟨h₁.trans (hLocal x y hy z),h₂.trans (hLocal x y hy z),h₃.trans (hLocal x y hy z)⟩

end
end ColdStartV13.VisitActualAdjointRawClockInputs

