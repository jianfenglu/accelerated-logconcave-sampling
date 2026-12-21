import ColdStartV13.VisitImpulseNativeExactHeadShape
import ColdStartV13.VisitImpulseNativeExactLocalReads
import ColdStartV13.VisitImpulseEntropyNativeCore

namespace ColdStartV13.VisitEdropImpulseHeadRead
open ContinuousLinearMap
open scoped BigOperators
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitRankOneGaussian ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitSparePhysical
open ColdStartV13.InitialBlockCoordinates
noncomputable section
variable {p h d n : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- Cancel the original comparison shear in the actual pre-noise read.
The read is (X+bW,W), with W unchanged from its true upper projection. -/
theorem head (F : Frame p q L X) (J Q : X→L[ℝ]ArraySpace n d)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) (y : State d n) (b : ℝ) :
    let u := VisitImpulseNativeExactHead.formula F J y
    (u.1+b • Q.adjoint u.2-(1/2:ℝ) • J.adjoint u.2,Q.adjoint u.2) =
      (y.1+b • Q.adjoint u.2,Q.adjoint u.2) := by
  intro u
  let z := J.adjoint y.2
  let B := initialBlock F (y.1,z)
  have hAt (x : X) : J.adjoint (J x)=x := DFunLike.congr_fun hJ x
  have hu : J.adjoint u.2=B := by
    change J.adjoint (y.2+J (B-z))=B
    rw [map_add,hAt]
    change z+(B-z)=B
    abel
  rw [hu]
  apply Prod.ext
  · change y.1+(1/2:ℝ) • B+b • Q.adjoint u.2-(1/2:ℝ) • B=y.1+b • Q.adjoint u.2
    abel
  · rfl

/-- The head at the genuine clipped tree leaves the original X in the
pre-noise law. No transport or moment assumption enters this equality. -/
theorem actual (F : Frame p q L X) (g₁ g₂ b : ℝ) (z : State d (M p h))
    (Q : X→L[ℝ]ArraySpace (M p h) d) :
    let J := lift (d:=d) (basis (slot (p:=p) (h:=h) none))
    let u := VisitImpulseNativeExactHead.formula F J (VisitImpulseNativeExactLocal.formula F g₁ g₂ z)
    (u.1+b • Q.adjoint u.2-(1/2:ℝ) • J.adjoint u.2,Q.adjoint u.2) =
      (z.1+b • Q.adjoint u.2,Q.adjoint u.2) := by
  intro J u
  have hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X :=
    lift_isometry (d:=d) (basis (slot (p:=p) (h:=h) none)) (basis_unit _)
  exact (head F J Q hJ (VisitImpulseNativeExactLocal.formula F g₁ g₂ z) b).trans
    (congrArg (fun x : X=>(x+b • Q.adjoint u.2,Q.adjoint u.2))
      (VisitImpulseNativeExactLocalReads.root F g₁ g₂ z).1)

/-- The root axis contributes precisely its original scalar e coefficient
to the read after the actual Φ⁰ local update, using the original X,Z. -/
theorem root_contribution (F : Frame p q L X) (g₁ g₂ : ℝ) (z : State d (M p h))
    (e : Fin (M p h)→ℝ) :
    let i := slot (p:=p) (h:=h) none
    let J := lift (d:=d) (basis i)
    let Q := lift (d:=d) e
    let y := VisitImpulseNativeExactLocal.formula F g₁ g₂ z
    let u := VisitImpulseNativeExactHead.formula F J y
    let Z := J.adjoint z.2
    Q.adjoint u.2=Q.adjoint y.2+e i • (initialBlock F (z.1,Z)-Z) := by
  intro i J Q y u Z
  have hSame : y.1=z.1 ∧ J.adjoint y.2=Z :=
    VisitImpulseNativeExactLocalReads.root F g₁ g₂ z
  have he : (∑ j,e j*basis i j)=e i := by
    simp [basis,mul_ite]
  have hQJ : Q.adjoint.comp J=(e i) • ContinuousLinearMap.id ℝ X := by
    change (lift (d:=d) e).adjoint.comp (lift (basis i))=_
    rw [VisitImpulseReferenceRead.lift_dot,he]
  have hAt (v : X) : Q.adjoint (J v)=e i • v := by
    have hv := DFunLike.congr_fun hQJ v
    exact hv
  change Q.adjoint (y.2+J (initialBlock F (y.1,J.adjoint y.2)-J.adjoint y.2))=_
  rw [map_add,hAt,hSame.1,hSame.2]

end
end ColdStartV13.VisitEdropImpulseHeadRead
#print axioms ColdStartV13.VisitEdropImpulseHeadRead.head
#print axioms ColdStartV13.VisitEdropImpulseHeadRead.actual
#print axioms ColdStartV13.VisitEdropImpulseHeadRead.root_contribution
