import ColdStartV13.VisitMeanForceFinalLiteralPressure
import ColdStartV13.ScheduledComparisonLaw

/-! Exact manuscript pressure at a frozen comparison phase. Both
the regularity premise and the positive clock range are discharged
on the actual original phase sequence and precision schedule. -/
namespace ColdStartV13.VisitMeanForceManuscriptPressure
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitMeanForceLiteralPressureRead (g)
open ColdStartV13.VisitMeanForcePressurePolynomial (qPolynomial)
open ColdStartV13.VisitMeanForceSurvivalBudget (pressureT)
open ColdStartV13.HeatFlowVelocity ColdStartV13.ScoreAlgebra
open scoped ENNReal
noncomputable section
variable {d : ℕ}

theorem parameter_range (C : Data d) :
    0<Precision.ξ C.A C.k C.κ ∧ Precision.ξ C.A C.k C.κ≤1/2 := by
  have hk : 1≤C.k := (by decide : 1≤16).trans C.k16
  have hκ : 0≤C.κ := zero_le_one.trans C.hk
  have hm : 0<Precision.m C.A C.k C.κ := Precision.m_pos hk hκ
  have hm₁ : Precision.m C.A C.k C.κ≤1 := by
    unfold Precision.m
    exact (div_le_one (add_pos_of_nonneg_of_pos hκ C.pars.1)).mpr (le_add_of_nonneg_left hκ)
  have hs : Real.sqrt (Precision.m C.A C.k C.κ)≤1 := Real.sqrt_le_one.mpr hm₁
  constructor
  · exact mul_pos (by norm_num) (Real.sqrt_pos.2 hm)
  · calc
      Precision.ξ C.A C.k C.κ≤(1/32:ℝ)*1 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _≤1/2 := by norm_num

theorem manuscript : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (history : ℕ→ℝ×ℝ) (jstep step : ℕ)
      (ν : Measure (Space d)) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞),
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame (C.H-1) ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (C.H-1) ξ history (jstep+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    (∫⁻S,∫⁻x,ENNReal.ofReal (ξ*forceGap (heatPotential (prior C) 1) x
      (gradient (heatPotential (prior C) 1) x) (g C.frame C.H (Λ.condKernel x) x S) ξ)
      ∂Λ.fst ∂law d step) ≤
      qPolynomial C.q⁻¹*(ENNReal.ofReal (ξ^2)*Data.excess Λ ν+
        ENNReal.ofReal C.a*pressureT C step Λ ν Ipos) := by
  obtain ⟨Amin,hA⟩ := VisitMeanForceFinalLiteralPressure.actual
  refine ⟨Amin,?_⟩
  intro d C hC history jstep step ν hν Ipos ξ Λ hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (C.H-1) ξ history (jstep+1)).1
  exact hA C hC step Λ (phaseLaw_hasMoment C.frame (C.H-1) ξ history (jstep+1)).2
    ν hKL Ipos ξ (parameter_range C).1 (parameter_range C).2

#print axioms parameter_range
#print axioms manuscript
end
end ColdStartV13.VisitMeanForceManuscriptPressure
