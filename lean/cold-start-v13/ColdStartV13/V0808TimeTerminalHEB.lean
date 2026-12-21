import ColdStartV13.V0808TimeTerminalENNBills
import ColdStartV13.V0808TimeTerminalWeight

/-! Quantitative terminal price for the entire canonical fixed-p HEB
right-hand side, on the actual original history. No moment bound or new
admissibility premise beyond the original sufficiently-large schedule. -/
namespace ColdStartV13.V0808TimeTerminalHEB
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.V0808InitialHEBWeightedRay (gram)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808TimeTerminalCompact (cap)
noncomputable section
variable {d : ℕ}

def rhs (D : Inputs d) (t p : ℝ) : ℝ≥0∞ :=
  let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
  letI := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let s := sampleLength (1/16) D.g₁ D.g₂
  2*fisher D.C D.depth D.ξ D.hist D.step+
    (2*(∫⁻ x,scoreEnergy D.C t Λ (zeroLocal D.C.p D.C.H) s x p ∂Λ.fst)+
      (pricedRead (grid:=D.C.p) D.C.H Λ s p (star D.C t)+
        ENNReal.ofReal ((12*priceC D.C.q)^2*D.C.a)*pricedRead (grid:=D.C.p) D.C.H Λ s p (gram D.C)))

theorem original :
    ∃ Amin : ℕ, ∀ {d : ℕ} (D : Inputs d), Amin≤D.C.A →
      ∀ (_i : Root D.C.p) (_a : Prefix D.C.p D.C.H) (_u : D.C.ClockChoice)
        (_hξ : 0<D.ξ) (_hpaths : Function.Injective D.paths)
        {t p : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (_hp : 10≤p) (_hu : p≤endPoint D.C.L+6),
      let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
      let I := fisher D.C D.depth D.ξ D.hist D.step
      let K := Data.excess Λ (heatLaw D.reference 1)
      rhs D t p ≤ ENNReal.ofReal (2*I.toReal+
        (2*((D.C.q⁻¹)^660*(1+K.toReal))+(D.C.q⁻¹)^106*K.toReal)) := by
  obtain ⟨A,hA⟩:=V0808TimeTerminalCompact.compact
  refine ⟨A,?_⟩
  intro d D hCA i a u hξ hpaths t p ht hp hu Λ I K
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let : IsProbabilityMeasure D.reference := D.reference_probability
  let ν := heatLaw D.reference 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw D.reference 1
  have hKL := V0808GainOldEntropy.actual D.C.frame D.depth hξ D.hist D.step D.reference
  have hS := VisitGaussianDirection.sampleLength_small D.g₁ D.g₂
  have hLag := (hA D.C hCA i a u Λ ν hKL ht hS hp hu).2
  have hW := V0808TimeTerminalWeight.priced D hξ hpaths ht hp hu
  have hI : I≠⊤ := ENNReal.ofReal_ne_top
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hq₀ := (show (0:ℝ)≤2 by norm_num).trans (V0808InitialHighNumeric.qInv_ge_two D.C)
  rw [V0808TimeTerminalCompact.enn_bill (pow_nonneg hq₀ 660) (pow_nonneg hq₀ 106) I K hI hK]
  exact add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hLag) hW)

end
end ColdStartV13.V0808TimeTerminalHEB
#assert_standard_axioms ColdStartV13.V0808TimeTerminalHEB.original
