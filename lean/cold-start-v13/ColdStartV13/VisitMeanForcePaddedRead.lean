import ColdStartV13.VisitMeanForceTraceRestriction
import ColdStartV13.VisitMeanForceSourceWeak

/-! Exact original padded-array leaf mean-force read and its full
gain-direction differential, on the same raw variables and old chart. -/
namespace ColdStartV13.VisitMeanForcePaddedRead
open Set MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitMeanForceLeafDirection
open ColdStartV13.VisitMeanForceAncestralRead ColdStartV13.VisitMeanForceTraceRestriction
open ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientReadJets
noncomputable section
variable {p h d:ℕ} {q L:ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d

theorem center_actual (F:Frame p q L X) (hp:1≤p) (i:Root p) (l:List (Clock p))
    (hl:l.length≤h) (P:Program X l.length)
    (hTrace:∀g₁ g₂ (z:Input p (h+1) d),
      chart P (rawTrace g₁ g₂ i.val z l)=obsTrace F hp g₁ g₂ i.val z l hl ∧
      center P (obsTrace F hp g₁ g₂ i.val z l hl)=rawCenter F g₁ g₂ i.val l z)
    (g₁ g₂:ℝ) (x:X) (y:Y):
    leafCenter P x (traceLift i l hl y)=VisitCoefficientFreshPhysicalCenter.center F x i.val l y:=by
  let z:=compactDraw g₁ g₂ x y
  have hx:z.1.1=x:=rfl
  have ht:=hTrace g₁ g₂ z
  have hLeaf:=leaf_actual F hp l hl P i.val g₁ g₂ z ht.1 ht.2
  rw [hx] at hLeaf
  rw [true_read i l hl g₁ g₂ x y,hLeaf]
  unfold rawCenter
  rw [hx]
  exact (physical_center F g₁ g₂ x y i l hl).symm

theorem leaf_force_smooth {n:ℕ} (P:Program X n) (hP:smooth 1 P)
    (Q:X→X) (hQ:ContDiff ℝ 1 Q) (ξ:ℝ) (x:X):ContDiff ℝ 1 (leafForceRead P Q ξ x):=by
  let A:=VisitStackProgramRoutes.Array X n
  have hi:ContDiff ℝ 1 (fun a:A=>(x,a)):=contDiff_const.prodMk contDiff_id
  have ho:ContDiff ℝ 1 (fun a:A=>observedArray P (x,a)):=(observed_reg P hP).comp hi
  have hc:ContDiff ℝ 1 (leafCenter P x):=(Center P).contDiff.comp (contDiff_const.prodMk ho)
  exact (hc.const_smul ξ).add (hQ.comp hc)

def paddedRead (i:Root p) (l:List (Clock p)) (hl:l.length≤h)
    (P:Program X l.length) (Q:X→X) (ξ:ℝ) (x:X) (y:Y):X :=
  leafForceRead P Q ξ x (traceLift i l hl y)

theorem padded_direction (i:Root p) (l:List (Clock p)) (hl:l.length≤h)
    (P:Program X l.length) (hP:smooth 1 P) (hOutput:pureOutput P)
    (Q:X→X) (hQ:ContDiff ℝ 1 Q) (ξ:ℝ) (x:X) (y:Y) (z:X)
    (ζ:Reduction p (h+1)) (s β:ℝ):
    let e:=tangent β (retained p (h+1) ζ s) (bare p (h+1) ζ)
    let a:=traceLift i l hl y
    let c:=traceCoeff i e l hl
    let w:=rootTime P • z+Center P (0,liftField P (colArray c z) (x,a))
    fderiv ℝ (paddedRead i l hl P Q ξ x) y (lift e z)=
      ξ • w+fderiv ℝ Q (leafCenter P x a) w:=by
  intro e a c w
  have hf:HasFDerivAt (leafForceRead P Q ξ x) (fderiv ℝ (leafForceRead P Q ξ x) a) a:=
    ((leaf_force_smooth P hP Q hQ ξ x).differentiable one_ne_zero a).hasFDerivAt
  have hp:HasFDerivAt (paddedRead i l hl P Q ξ x)
      ((fderiv ℝ (leafForceRead P Q ξ x) a).comp (traceLift i l hl)) y:=
    hf.comp y (traceLift i l hl).hasFDerivAt
  rw [hp.fderiv,ContinuousLinearMap.comp_apply,restricted_column]
  exact force_direction P hP hOutput c (momentum_direction i ζ s β l hl) Q ξ x a z
    (hQ.differentiable one_ne_zero _)

end
end ColdStartV13.VisitMeanForcePaddedRead
#print axioms ColdStartV13.VisitMeanForcePaddedRead.center_actual
#print axioms ColdStartV13.VisitMeanForcePaddedRead.padded_direction
