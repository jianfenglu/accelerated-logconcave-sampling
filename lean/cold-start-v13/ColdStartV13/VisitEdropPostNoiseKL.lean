import ColdStartV13.VisitEdropPostNoiseReference
import ColdStartV13.VisitEdropActualPostNoise
import ColdStartV13.VisitGaussianDirection
import ColdStartV13.VisitImpulseNativeRootAvLog
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace ColdStartV13.VisitEdropPostNoiseKL
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.ComparisonMomentStep ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped ENNReal MeasureTheory
noncomputable section

section Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Data processing for the two physical refresh noises exactly as drawn. -/
theorem contraction (μ ν : Measure (E×E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s ξ : ℝ) :
    klDiv (noisyPhase μ s ξ) (noisyPhase ν s ξ) ≤ klDiv μ ν := by
  let Γ : Measure (E×E) := (stdGaussian E).prod (stdGaussian E)
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=E) s ξ
  have h := klDiv_map_le (μ.prod Γ) (ν.prod Γ) hL.continuous.measurable
  have hEq : klDiv (μ.prod Γ) (ν.prod Γ) = klDiv μ ν := by
    have hK := klDiv_compProd_left μ ν (Kernel.const (E×E) Γ)
    rwa [Measure.compProd_const,Measure.compProd_const] at hK
  rw [hEq] at h
  exact h

/-- Exact relative reference through the original physical refresh. -/
theorem fixed (μ : Measure (E×E)) [IsFiniteMeasure μ] (ν : Measure E)
    [IsProbabilityMeasure ν] {s ξ : ℝ} (hs : 0≤s) (hs₁ : s≤1) (hξ : 0≤ξ) :
    klDiv (noisyPhase μ s ξ) ((heatLaw ν 1).prod (stdGaussian E)) ≤
      klDiv μ ((heatLaw ν (1-s^2)).prod (stdGaussian E)) := by
  let ρ := heatLaw ν (1-s^2)
  let : IsProbabilityMeasure ρ := isProbabilityMeasure_heatLaw _ _
  have h : klDiv (noisyPhase μ s ξ) (noisyPhase ((heatLaw ν (1-s^2)).prod (stdGaussian E)) s ξ) ≤
      klDiv μ ((heatLaw ν (1-s^2)).prod (stdGaussian E)) := contraction μ (ρ.prod (stdGaussian E)) s ξ
  rw [VisitEdropPostNoiseReference.actual ν hs hs₁ hξ] at h
  exact h
end Gaussian

open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.GibbsCurvature
open ColdStartV13.VisitImpulseNativeRootAvLog
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The actual next phase, leaving the realized past unchanged and using
the actual pre-noise phase and new Gaussian pair. -/
theorem current (F : Frame p q L X) (n : ℕ) {ξ : ℝ} (hξ : 0≤ξ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) (g₁ g₂ : ℝ) (ν : Measure X) [IsProbabilityMeasure ν] :
    klDiv (phaseLaw F n ξ (Function.update history j (g₁,g₂)) (j+1))
        ((heatLaw ν 1).prod (stdGaussian X)) ≤
      klDiv (preNoiseKernel F n ξ j (pastLengths j history,sampleLength (1/16) g₁ g₂))
        ((heatLaw ν (1-(length g₁ g₂)^2)).prod (stdGaussian X)) := by
  rw [VisitEdropActualPostNoise.current F n ξ j history g₁ g₂]
  have hS := ColdStartV13.VisitGaussianDirection.sampleLength_small g₁ g₂
  have hb : length g₁ g₂≤1 := by unfold length; linarith [hS.2]
  exact fixed _ ν (length_pos _ _).le hb hξ

/-- Instantiate the source Gibbs reference, including the actual static
native impulse law already identified with the scheduled conditional law. -/
theorem native (C : Data d) (hh : h≤C.k) {ξ : ℝ} (hξ : 0≤ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ) :
    klDiv (phaseLaw C.frame h ξ (Function.update history (jstep+1) (g₁,g₂)) (jstep+2))
        ((heatLaw (ref C) 1).prod (stdGaussian X)) ≤
      klDiv (VisitImpulseNativeExactClockTerms.impulseLaw C h ξ history jstep time g₁ g₂)
        ((heatLaw (ref C) (1-(length g₁ g₂)^2)).prod (stdGaussian X)) := by
  let : IsProbabilityMeasure (ref C) := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  rw [VisitEdropNativePreNoiseLaw.actual C hh ξ history jstep time g₁ g₂]
  exact current C.frame h hξ history (jstep+1) g₁ g₂ (ref C)

end
end ColdStartV13.VisitEdropPostNoiseKL
#print axioms ColdStartV13.VisitEdropPostNoiseKL.contraction
#print axioms ColdStartV13.VisitEdropPostNoiseKL.fixed
#print axioms ColdStartV13.VisitEdropPostNoiseKL.current
#print axioms ColdStartV13.VisitEdropPostNoiseKL.native
