import ColdStartV13.VisitMeanForceSurvivalBudget

/-! The measurable λ-independent numerical envelope for the original
native gain action. This is the exact positive bill used before
choosing or lifting any static comparison coupling. -/
namespace ColdStartV13.VisitMeanForcePaidGainEnvelope
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitLengthDensity ColdStartV13.ClockSurvivalTablePrice
open ColdStartV13.VisitMeanForceSurvivalBudget
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => ℝ×(X×ℝ)

theorem actual (C : Data d) (step : ℕ) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) (Ipos : ℝ≥0∞) (ξ : ℝ) :
    (∫⁻S,∫⁻z,ENNReal.ofReal S*(∫⁻t in Ioc (0:ℝ) S, price C u ζ Λ ξ (t,z))
        ∂phase C Λ ∂law d step) ≤
      ENNReal.ofReal hi*(ENNReal.ofReal (4*ξ^2)*
        (ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν)+
        ENNReal.ofReal ((2:ℝ)^86*(C.q⁻¹)^24*C.a)*
          (Data.pricePolynomial C.q⁻¹*pressureT C step Λ ν Ipos)) := by
  let : IsProbabilityMeasure (OuterTableColumns.bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let ρ := phase C Λ
  let _ : IsProbabilityMeasure ρ := by unfold ρ phase; infer_instance
  let I := ENNReal.ofReal (4*ξ^2)
  let J := ENNReal.ofReal ((2:ℝ)^86*(C.q⁻¹)^24*C.a)
  have hS : Measurable (scoreAt C ζ Λ) := VisitMeanForceCostObservable.score C ζ Λ
  have ht : (0:ℝ) ∈ Icc 0 (1/2) := by norm_num
  have hR : Measurable (tableAt C u ζ Λ) := VisitMeanForceCostObservable.table C ht u ζ Λ
  have hP : Measurable (price C u ζ Λ ξ) :=
    (measurable_const.mul hS).add (measurable_const.mul hR)
  refine (VisitMeanForcePositiveSurvival.paid ρ d step (price C u ζ Λ ξ) hP).trans ?_
  have hInner (s : ℝ) : (∫⁻z,price C u ζ Λ ξ (s,z) ∂ρ) =
      I*(∫⁻z,scoreAt C ζ Λ (s,z) ∂ρ)+J*(∫⁻z,tableAt C u ζ Λ (s,z) ∂ρ) := by
    let e := fun z : X×ℝ => (s,z)
    have he : Measurable e := measurable_const.prodMk measurable_id
    let sCost := fun z:X×ℝ=>scoreAt C ζ Λ (e z)
    let rCost := fun z:X×ℝ=>tableAt C u ζ Λ (e z)
    have hA : Measurable sCost := hS.comp he
    have hB : Measurable rCost := hR.comp he
    have hScaled : Measurable (fun z:X×ℝ=>I*sCost z) := measurable_const.mul hA
    change (∫⁻z,I*sCost z+J*rCost z ∂ρ) = I*(∫⁻z,sCost z ∂ρ)+J*(∫⁻z,rCost z ∂ρ)
    calc
      _ = (∫⁻z,I*sCost z ∂ρ)+(∫⁻z,J*rCost z ∂ρ) := lintegral_add_left hScaled _
      _ = _ := congrArg₂ (·+·) (lintegral_const_mul I hA) (lintegral_const_mul J hB)
  simp_rw [hInner]
  let S := fun s=>∫⁻z,scoreAt C ζ Λ (s,z) ∂ρ
  let R := fun s=>∫⁻z,tableAt C u ζ Λ (s,z) ∂ρ
  have hSs : Measurable S := hS.lintegral_prod_right'
  have hRs : Measurable R := hR.lintegral_prod_right'
  have hLeft : Measurable (fun s:ℝ=>I*S s) := measurable_const.mul hSs
  refine mul_le_mul' le_rfl ?_
  change (∫⁻s,I*S s+J*R s ∂survivalMeasure d step) ≤ _
  calc
    _ = (∫⁻s,I*S s ∂survivalMeasure d step)+(∫⁻s,J*R s ∂survivalMeasure d step) :=
      lintegral_add_left hLeft _
    _ = I*(∫⁻s,S s ∂survivalMeasure d step)+J*(∫⁻s,R s ∂survivalMeasure d step) :=
      congrArg₂ (·+·) (lintegral_const_mul I hSs) (lintegral_const_mul J hRs)
    _ ≤ _ := add_le_add
      (mul_le_mul' le_rfl (VisitMeanForceSurvivalBudget.score C step ζ Λ ν hKL))
      (mul_le_mul' le_rfl (VisitMeanForceSurvivalBudget.table C step u ζ Λ ν hKL Ipos))

end
end ColdStartV13.VisitMeanForcePaidGainEnvelope
#print axioms ColdStartV13.VisitMeanForcePaidGainEnvelope.actual
