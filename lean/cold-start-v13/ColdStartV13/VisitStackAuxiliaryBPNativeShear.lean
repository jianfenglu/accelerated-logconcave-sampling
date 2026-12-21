import ColdStartV13.VisitTerminalFullArrayPack

namespace ColdStartV13.VisitStackAuxiliaryBPNativeShear
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitTerminalActualTreeShear (shear)
open scoped BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "T" => State d (M p h)
local notation "S" => B p h d

def shearPack (t : ℝ) : S≃S :=
  Equiv.prodCongr (shear t) (Equiv.refl (N p h→X×X))

def shearAmbient (t : ℝ) (y : T) : T :=
  (y.1+t • peek (slot (p:=p) (h:=h) none) y,y.2)

def unshearAmbient (t : ℝ) : T→L[ℝ]T :=
  ((ContinuousLinearMap.fst ℝ X (ArraySpace (M p h) d))-t • peek (slot (p:=p) (h:=h) none)).prod
    (ContinuousLinearMap.snd ℝ X (ArraySpace (M p h) d))

theorem fill_spatial (x : X) :
    fill p h d ((x,0),0)=(x,0) := by
  refine Prod.ext rfl ?_
  change (∑j:Ix p h,(lift (basis (slot j))).comp (elem j)) ((x,0),0)=0
  simp only [sum_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : elem j ((x,0),0)=0 := by
    rcases j with (_|j)
    · rfl
    · rcases j with (j|j) <;> rfl
  rw [h,map_zero]

/-- The packed root shear lifts to the literal ambient root shear;
no relabeling or determinant-dependent component intervenes. -/
theorem factor (E : S≃S) (t : ℝ) :
    (⇑(native (E.trans (shearPack t))))=shearAmbient t ∘ ⇑(native E) := by
  funext y
  let x := E (pack p h d y)
  have hP := read_replace _ _ (right_inv p h d) E y
  have hR : peek (slot (p:=p) (h:=h) none) (native E y)=x.1.2 :=
    congrArg (fun z : S=>z.1.2) hP
  have hd : (shearPack t) x-x=((t • x.1.2,0),0) := by
    change ((x.1.1+t • x.1.2,x.1.2),x.2)-x=_
    ext <;> simp
  have hdiff : (shearPack t) x-pack p h d y=(x-pack p h d y)+((t • x.1.2,0),0) := by
    rw [←hd]
    abel
  change y+fill p h d ((shearPack t) x-pack p h d y)=_
  rw [hdiff,map_add,fill_spatial,←add_assoc]
  change native E y+(t • x.1.2,0)=shearAmbient t (native E y)
  apply Prod.ext
  · change (native E y).1+t • x.1.2=(native E y).1+t • peek (slot (p:=p) (h:=h) none) (native E y)
    rw [hR]
  · change (native E y).2+0=(native E y).2
    exact add_zero _

/-- Exact deterministic inverse removal of the shear before taking
the ambient native log-covector and tested directions. -/
theorem inverse (E : S≃S) (t : ℝ) (y : T) :
    (native (E.trans (shearPack t))).symm y=(native E).symm (unshearAmbient t y) := by
  apply (native (E.trans (shearPack t))).injective
  rw [Equiv.apply_symm_apply,factor,Function.comp_apply,Equiv.apply_symm_apply]
  change y=(y.1-t • peek (slot (p:=p) (h:=h) none) y+t • peek (slot (p:=p) (h:=h) none) y,y.2)
  rw [sub_add_cancel]

end
end ColdStartV13.VisitStackAuxiliaryBPNativeShear
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeShear.factor
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeShear.inverse
