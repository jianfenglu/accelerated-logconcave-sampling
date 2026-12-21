import ColdStartV13.VisitImpulseNativeExactLocalReads
import ColdStartV13.VisitImpulseEntropyNativeCore
import ColdStartV13.VisitImpulseActualStaticConsumer

namespace ColdStartV13.VisitEdropImpulseLocalProjection
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitImpulseNativeExactLocal
open ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSubarrayCoordinates
open scoped BigOperators
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)

theorem lift_single {n : ℕ} (e : Fin n→ℝ) (i : Fin n) (w : X) :
    (lift (d:=d) e).adjoint (lift (basis i) w)=e i • w := by
  have he : (∑ j,e j*basis i j)=e i := by simp [basis,mul_ite]
  have hb := DFunLike.congr_fun (VisitImpulseReferenceRead.lift_dot (d:=d) e (basis i)) w
  rw [he] at hb
  exact hb

/-- The exact full native insertion projected onto its original row
weights. No mass or contribution is silently discarded. -/
theorem fill_read (e : Fin (M p h)→ℝ) (a : B p h d) :
    (lift (d:=d) e).adjoint (fill p h d a).2 =
      ∑ j : Ix p h,e (slot j) • elem j a := by
  change (lift (d:=d) e).adjoint ((∑ j : Ix p h,(lift (basis (slot j))).comp (elem j)) a)=_
  simp only [sum_apply,ContinuousLinearMap.comp_apply,map_sum,lift_single]

/-- The exact original Φ⁰ bulk projection: auxiliary draws have literal
zero e-weight, root and position reads are unchanged in the local update,
and only the original internal physical G increments remain. -/
theorem actual (F : Frame p q L X) (g₁ g₂ : ℝ) (z : E) :
    let G := fun _j : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length=>(1:ℝ)
    let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
      congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    let e := fun j : Fin (M p h)=>spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) G)
        (j.cast eqn.symm)
    let v := pack p h d z
    let u := core F g₁ g₂ v
    (lift (d:=d) e).adjoint (formula F g₁ g₂ z).2 =
      (lift (d:=d) e).adjoint z.2+
        ∑ w : N p h,e (slot (some (.inr w))) • ((u.2 w).2-(v.2 w).2) := by
  intro G eqn e v u
  let a := u-v
  have hAux (w : N p h) : e (slot (some (.inl w)))=0 :=
    VisitImpulseOriginalProjection.auxiliary_zero g₁ g₂ G w
  have hRoot : elem (none : Ix p h) a=0 := by
    change (u.1.2-v.1.2)=0
    exact sub_self _
  have hPhys (w : N p h) :
      elem (some (.inr w)) a=(u.2 w).2-(v.2 w).2 := rfl
  change (lift (d:=d) e).adjoint (z.2+(fill p h d a).2)=_
  rw [map_add,fill_read,Fintype.sum_option,Fintype.sum_sum_type]
  simp only [hRoot,smul_zero,zero_add,hAux,zero_smul,Finset.sum_const_zero,hPhys]

end
end ColdStartV13.VisitEdropImpulseLocalProjection
#print axioms ColdStartV13.VisitEdropImpulseLocalProjection.fill_read
#print axioms ColdStartV13.VisitEdropImpulseLocalProjection.actual
