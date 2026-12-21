import ColdStartV13.VisitTerminalFullArrayPack
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitStackAuxiliaryBPNativeDisplacement
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTraceExtension
open scoped BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "T" => State d (M p h)
local notation "S" => B p h d

/-- The native chart changes only its genuine packed coordinates.
The differential of its inverse does not move a complement direction. -/
theorem range_diff (E : S≃S) (y u : T)
    (hI : DifferentiableAt ℝ (native E).symm y) :
    let w := u-fderiv ℝ (native E).symm y u
    w=fill p h d (pack p h d w) := by
  intro w
  let D : T→L[ℝ]T := ContinuousLinearMap.id ℝ T-(fill p h d).comp (pack p h d)
  have hz (x : S) : D (fill p h d x)=0 := by
    have hx := DFunLike.congr_fun (right_inv p h d) x
    change pack p h d (fill p h d x)=x at hx
    change fill p h d x-fill p h d (pack p h d (fill p h d x))=0
    rw [hx,sub_self]
  have hf : (⇑D) ∘ (⇑(native E).symm)=⇑D := by
    funext z
    change D (z+fill p h d (E.symm (pack p h d z)-pack p h d z))=D z
    rw [map_add,hz,add_zero]
  have hd := congrArg (fun f : T→T=>fderiv ℝ f y) hf
  rw [fderiv_comp y D.differentiableAt hI] at hd
  simp only [D.fderiv] at hd
  have hu := DFunLike.congr_fun hd u
  change D (fderiv ℝ (native E).symm y u)=D u at hu
  have hw : D w=0 := by
    change D (u-fderiv ℝ (native E).symm y u)=0
    rw [map_sub,hu,sub_self]
  exact sub_eq_zero.mp hw

/-- On the preshear tree the old position is preserved exactly. Each
inverse array displacement splits into one root and the labelled
W,G output blocks, not into new conditional scores. -/
theorem partition (E : S≃S) (hX : ∀x,(E x).1.1=x.1.1)
    (y u : T) (hI : DifferentiableAt ℝ (native E).symm y) :
    let w := u-fderiv ℝ (native E).symm y u
    let P := pack p h d w
    w.1=0 ∧ w.2=(lift (basis (slot none))) P.1.2+
       ∑ i:N p h,((lift (basis (slot (some (.inl i))))) (P.2 i).1+
                  (lift (basis (slot (some (.inr i))))) (P.2 i).2) := by
  intro w P
  have hIX (x : S) : (E.symm x).1.1=x.1.1 := (hX (E.symm x)).symm.trans
    (congrArg (fun a : S=>a.1.1) (E.apply_symm_apply x))
  let R := ContinuousLinearMap.fst ℝ X A
  have hf : (⇑R) ∘ (⇑(native E).symm)=⇑R := by
    funext z
    change z.1+((E.symm (pack p h d z)).1.1-(pack p h d z).1.1)=z.1
    rw [hIX,sub_self,add_zero]
  have hd := congrArg (fun f : T→X=>fderiv ℝ f y) hf
  rw [fderiv_comp y R.differentiableAt hI] at hd
  simp only [R.fderiv] at hd
  have hu := DFunLike.congr_fun hd u
  change (fderiv ℝ (native E).symm y u).1=u.1 at hu
  have hPos : w.1=0 := by
    change u.1-(fderiv ℝ (native E).symm y u).1=0
    rw [hu,sub_self]
  refine ⟨hPos,?_⟩
  have hw := congrArg Prod.snd (range_diff E y u hI)
  change w.2=(∑j:Ix p h,(lift (basis (slot j))).comp (elem j)) P at hw
  rw [hw]
  simp only [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [_root_.add_apply,sum_apply,ContinuousLinearMap.comp_apply]
  rw [Finset.sum_add_distrib]
  rfl

end
end ColdStartV13.VisitStackAuxiliaryBPNativeDisplacement
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeDisplacement.range_diff
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeDisplacement.partition
