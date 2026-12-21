import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldHEBWeighted
import ColdStartV13.V0808InitialHEBGramBudget
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! Native initial held W charge on the sampled length and the actual
phase/bracket/compact-tape law. Preserve the written s·Z_* term exactly;
only the Gram term is majorized by the discrete root bill. -/
namespace ColdStartV13.V0808InitialHeldWeightedAv
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (gram)
open ColdStartV13.V0808InitialHEBGramFixed (rootBill)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant tailConstant)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

def bracketRead (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) (F : Q→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x,∫⁻ p,
    let b := gain (max 10 p)
    let e := full b (retained C.p C.H ζ s)
    ∫⁻ y,F (x,(readBlock (0 : Fin (Total C.p C.H+1)) y,z (Λ.condKernel x) b (normalizedRead b e y)))
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis b e) b).fst
    ∂bracketMeasure C.L ∂Λ.fst

theorem exactStar (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    bracketRead C Λ ζ s (star C t)=C.Z ht u Λ ζ none s :=
  V0808InitialHEBRootStarTable.actual C ht u Λ ζ hs

theorem gramPrice (C : Data d) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    bracketRead C Λ ζ s (gram C)≤rootBill C u ζ Λ s :=
  V0808InitialHEBGramIntegral.actual C u ζ Λ hs

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) :
    let ζ := zeroLocal C.p C.H
    let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
    let K := ENNReal.ofReal (C.q⁻¹^60)*Data.excess Λ ν
    (∫⁻ s,ENNReal.ofReal s*(bracketRead C Λ ζ s (star C t)+
      c*bracketRead C Λ ζ s (gram C)) ∂law d step) ≤
      (∫⁻ s,ENNReal.ofReal s*C.Z ht u Λ ζ none s ∂law d step)+
      (ENNReal.ofReal (1/16:ℝ)*c)*
        (ENNReal.ofReal (cutoffConstant C.L)*bill C step Λ ν Ipos+
          ENNReal.ofReal hi*(ENNReal.ofReal (tailConstant C.L)*K)) := by
  intro ζ c K
  let A := fun s : ℝ=>ENNReal.ofReal s*C.Z ht u Λ ζ none s
  let D := ENNReal.ofReal (1/16:ℝ)*c
  let G := rootBill C u ζ Λ
  have mA : Measurable A := measurable_id.ennreal_ofReal.mul (C.measurable_Z ht u Λ ζ none)
  have mG : Measurable G := V0808InitialHEBGramIntegral.bill_meas C u ζ Λ
  have hG := (V0808InitialHEBGramBudget.actual C step u Λ ν hKL ζ Ipos).2
  calc
    _ ≤ ∫⁻ s,A s+D*G s ∂law d step := by
      apply lintegral_mono_ae
      filter_upwards [length_support d step] with s hs
      rw [exactStar C ht u Λ ζ hs,mul_add]
      have hg : bracketRead C Λ ζ s (gram C)≤G s := gramPrice C u Λ ζ hs
      exact add_le_add le_rfl (by
        rw [←mul_assoc]
        exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hs.2) le_rfl) hg)
    _ = (∫⁻ s,A s ∂law d step)+D*(∫⁻ s,G s ∂law d step) := by
      rw [lintegral_add_left mA,lintegral_const_mul D mG]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hG)

end
end ColdStartV13.V0808InitialHeldWeightedAv
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedAv.exactStar
#print axioms ColdStartV13.V0808InitialHeldWeightedAv.exactStar
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedAv.gramPrice
#print axioms ColdStartV13.V0808InitialHeldWeightedAv.gramPrice
#assert_standard_axioms ColdStartV13.V0808InitialHeldWeightedAv.actual
#print axioms ColdStartV13.V0808InitialHeldWeightedAv.actual
