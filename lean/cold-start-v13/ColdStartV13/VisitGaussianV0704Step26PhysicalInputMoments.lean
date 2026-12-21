import ColdStartV13.VisitGaussianV0704NativeCacheMoments
import ColdStartV13.VisitGaussianV0704Step10PhysicalLaw

namespace ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianPhysicalLabels
open ColdStartV13.VisitGaussianV0704Step06JointCache (I nodeAt)
open ColdStartV13.VisitGaussianV0704Step08CacheRead ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitGaussianSupply ColdStartV13.ComparisonPhysicalDraws
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Each exact physical mark in the published internal forest has
√d RMS on the actual coupled realization. The chronology law, rather
than any independence assumption about a cached gain, proves this. -/
theorem mark (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (X P : E)
    (t : ℕ) (g₁ g₂ : ℝ) (i : I C) :
    let W := fun w=>Wmap C B (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) (addr (nodeAt C i))
    MemLp W 2 (baseMeasure d) ∧ lpNorm W 2 (baseMeasure d)=Real.sqrt (d:ℝ) := by
  intro W
  let J:=lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  let μ:=(stdGaussian (A C)).map (replaceProjection J P)
  let γ := stdGaussian E
  have hμ : Measurable (replaceProjection J P) := by unfold replaceProjection;fun_prop
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr inferInstance
  let F := (measurePreserving_eval (μ:=fun _ : I C=>γ) i).comp
    (measurePreserving_snd (μ:=μ) (ν:=Measure.pi fun _ : I C=>γ))
  have hA := VisitGaussianV0704Step10PhysicalLaw.actual C B bank X t g₁ g₂ (ofLp P)
  have hW : HasLaw W γ (baseMeasure d) := by
    simpa only [W,Function.comp_def,CNoise,CRoot,CArray,WithLp.toLp_ofLp] using (F.hasLaw.comp hA)
  exact of_std W hW

end
end ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments
#print axioms ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments.mark
