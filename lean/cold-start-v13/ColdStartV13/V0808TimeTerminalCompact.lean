import ColdStartV13.V0808GainGridRootFixedAv
import ColdStartV13.V0808MixedEarnedDelta
import ColdStartV13.V0808TimeTerminalAbsorb
import ColdStartV13.StandardAxiomAudit

/-! Fixed-s, fixed-precision original initial residual. No terminal moment
hypothesis: this is the existing two-mark native root estimate, identified
on the zero-local-gain measured row. -/
namespace ColdStartV13.V0808TimeTerminalCompact
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem compact :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (_u : C.ClockChoice)
        (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ {t s p : ℝ},t∈Icc (0:ℝ) (1/2) → s∈Icc (0:ℝ) (1/16) →
        10≤p → p≤endPoint C.L+6 →
        (∫⁻ x,V0808MixedEarnedDelta.original C Λ t s x p ∂Λ.fst)≤
          ENNReal.ofReal ((C.q⁻¹)^660)*(1+Data.excess Λ ν) ∧
        (∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)≤
          ENNReal.ofReal ((C.q⁻¹)^660)*(1+Data.excess Λ ν) := by
  obtain ⟨A,hA⟩:=V0808GainGridRootFixedAv.coarse
  refine ⟨A,?_⟩
  intro d C hCA i a u Λ _ ν _ hKL t s p ht hs hp hu
  obtain ⟨hS,hD⟩ := hA C hCA i a u Λ ν hKL (zeroLocal C.p C.H) ht hs hp hu
  exact ⟨(lintegral_congr (fun x=>V0808MixedEarnedDelta.fixed C Λ t s x p)).le.trans hD,hS⟩


end
end ColdStartV13.V0808TimeTerminalCompact
#assert_standard_axioms ColdStartV13.V0808TimeTerminalCompact.compact
#assert_standard_axioms ColdStartV13.V0808TimeTerminalCompact.absorb
