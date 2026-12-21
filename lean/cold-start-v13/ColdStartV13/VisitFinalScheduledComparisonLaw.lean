import ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
import ColdStartV13.VisitFinalCanonicalImpulse

namespace ColdStartV13.VisitFinalScheduledComparisonLaw
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianPhysicalLabels ColdStartV13.VisitGaussianPhysicalPrefixReplay
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitGaussianV0704Step06JointCache ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.VisitGaussianV0704Step09Chronology ColdStartV13.VisitGaussianV0704Step11CanonicalMarks
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGaussianV0704Step12ComparisonLaw
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- The genuine same-conditioned-tape corrected comparison impulse, with
the literal renderer for the fresh chart and original scalar length. -/
def corrected (C : Data d) (B : ClockBank d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (w : Realization d) : E :=
  let b := (1/2:ℝ)*sampleLength (1/16) g₁ g₂
  let a := conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ (ofLp P) w
  let n := decorate C a ((VisitGaussianSupply.source w).step C.p t).fresh
  impulse C.frame (C.k/2-1) b X P (rootDraw C a)
    (Wmap C B n X (rootDraw C a)) (Gmap C n)

/-- The exact corrected physical implementation comparator has the
original fixed-length driver impulse law at the same fixed incoming
position and momentum. No numerical error estimate is used. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (X P : E)
    (t : ℕ) (g₁ g₂ : ℝ) :
    let s := sampleLength (1/16) g₁ g₂
    let n := C.k/2-1
    HasLaw (corrected C B X P t g₁ g₂)
      ((baseLaw C.p (n+1) d).map (fun z=>impulseAtLength C.frame n s ((X,P),z)))
      (baseMeasure d) := by
  intro s n
  have hH : C.k/2=n+1 := by
    have := C.k16
    dsimp only [n]
    omega
  have h := VisitFinalCanonicalImpulse.actual C.frame n (C.k/2) hH X P g₁ g₂
  change (baseLaw C.p (n+1) d).map (fun z=>impulseAtLength C.frame n s ((X,P),z)) =
    (VisitFinalCanonicalImpulse.conditionedPairLaw (p:=C.p) (C.k/2) P g₁ g₂).map
      (VisitFinalCanonicalImpulse.afterProjection C.frame (C.k/2) n X P ((1/2:ℝ)*s)) at h
  rw [h]
  exact VisitGaussianV0704Step12ComparisonLaw.actual C B bank X P ((1/2:ℝ)*s) t g₁ g₂

end
end ColdStartV13.VisitFinalScheduledComparisonLaw
#print axioms ColdStartV13.VisitFinalScheduledComparisonLaw.actual
