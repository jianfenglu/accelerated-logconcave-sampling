import ColdStartV13.VisitTerminalAllLayers
import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope

namespace ColdStartV13.VisitStackAuxiliaryBPNativeDeckRead
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "P" => X×X
local notation "T" => State d (M p h)
local notation "S" => B p h d

/-- Actual root and local fitted rows, viewed as functions of
their native raw antecedents. The preshear has unchanged spatial
coordinate, so this uses exactly the fixed-coordinate adjoint
correction of the original full-array telescope. -/
theorem actual (c : N p h→S→X) (φ : N p h→X→P≃P) (θ₀ : X→X≃X) :
    let R := extend (Equiv.refl X) (id : X→X) θ₀
    let E := (full level c φ h).trans (Equiv.prodCongr R (Equiv.refl (N p h→P)))
    let C := native E
    let center := fun i (x : T)=>c i (earlier level (level i) (pack p h d x))
    (∀x,(E x).1.1=x.1.1) ∧
    (∀y,getRow (p:=p) (h:=h) (d:=d) none y=
       θ₀ (C.symm y).1 (getRow (p:=p) (h:=h) none (C.symm y))) ∧
    (∀i y,rowRead (g:=p) (d:=d) i y=φ i (center i (C.symm y)) (rowRead i (C.symm y))) := by
  intro R E C center
  have hBase (a : S) : (E a).1 = (a.1.1,θ₀ a.1.1 a.1.2) := by
    change ((full level c φ h a).1.1,θ₀ (full level c φ h a).1.1 (full level c φ h a).1.2)=_
    rw [unchanged]
  have hRead (a : S) (i : N p h) : (E a).2 i=φ i (c i (earlier level (level i) a)) (a.2 i) := by
    change (full level c φ h a).2 i=_
    have hi : level i<h := i.property.1
    rw [every_row,ite_eq_left hi]
  have hNative (x : T) : pack p h d (C x)=E (pack p h d x) :=
    read_replace _ _ (right_inv p h d) E x
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [hBase a]
  · intro y
    have hy := congrArg (fun a : S=>a.1.2) (hNative (C.symm y))
    rw [C.apply_symm_apply] at hy
    exact hy.trans (congrArg Prod.snd (hBase (pack p h d (C.symm y))))
  · intro i y
    have hy := congrArg (fun a : S=>a.2 i) (hNative (C.symm y))
    rw [C.apply_symm_apply] at hy
    exact hy.trans (hRead (pack p h d (C.symm y)) i)

end
end ColdStartV13.VisitStackAuxiliaryBPNativeDeckRead
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeDeckRead.actual
