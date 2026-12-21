import ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
import ColdStartV13.VisitGaussianV0704Step08CacheRead
import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.VisitGaussianNativeGainRead

namespace ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step08CacheRead ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitGaussianSupply ColdStartV13.ComparisonPhysicalDraws
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Physical roots and gain reads genuinely used by both traversals.
The absent-path case is the original zero default, not another draw. -/
theorem cache (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let μ:=baseMeasure d
    let Z:=CRoot C P t g₁ g₂
    MemLp Z 2 μ ∧ lpNorm Z 2 μ≤‖P‖+Real.sqrt (d:ℝ) ∧
      ∀ path,let G:=fun w=>Gmap C (CNoise C P t g₁ g₂ w) path
      MemLp G 2 μ ∧ lpNorm G 2 μ≤‖P‖+Real.sqrt (d:ℝ) := by
  intro μ Z
  have hRoot := VisitGaussianV0704Step25PhysicalRowEnergy.actual C.p1 (C.k/2) t g₁ g₂
    (ofLp P) (rootSlot C.p (C.k/2))
  have hZ : MemLp Z 2 μ ∧ lpNorm Z 2 μ≤‖P‖+Real.sqrt (d:ℝ) := by
    exact ⟨hRoot.1,hRoot.2⟩
  refine ⟨hZ.1,hZ.2,?_⟩
  intro path
  classical
  by_cases h : ∃ k,(path,k)∈physicalWeights C.p (C.k/2)
  · have hEq : (fun w=>Gmap C (CNoise C P t g₁ g₂ w) path)=fun w=>
        readBlock (pickSlot (C.k/2) path) (CArray C P t g₁ g₂ w) := by
      funext w
      change cachedGain path (CArray C P t g₁ g₂ w)=_
      simp only [cachedGain,gain _ path h,Option.getD_some,WithLp.toLp_ofLp]
    rw [hEq]
    simpa only [μ,CArray,WithLp.toLp_ofLp] using
      (VisitGaussianV0704Step25PhysicalRowEnergy.actual C.p1 (C.k/2) t g₁ g₂
        (ofLp P) (pickSlot (C.k/2) path))
  · have hEq : (fun w=>Gmap C (CNoise C P t g₁ g₂ w) path)=(fun _=>0) := by
      funext w
      change cachedGain path (CArray C P t g₁ g₂ w)=_
      simp only [cachedGain,absent _ path h,Option.getD_none,WithLp.toLp_zero]
    rw [hEq]
    exact ⟨MemLp.zero',by rw [lpNorm_fun_zero];positivity⟩

end
end ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments
#print axioms ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments.cache
