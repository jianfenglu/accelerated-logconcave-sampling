import ColdStartV13.VisitStackWholeTreeScaledRestrict
import ColdStartV13.VisitStackNativeReadAddress

namespace ColdStartV13.VisitStackWholeTreeFrozenNativeRead
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaledObservedRead
open ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreeScaledRestrict (scale_pull select_norm)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open scoped NNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "Y" => ArraySpace m d
local notation "S" => State d m

/-- The actual local chronological read along a frozen *full* physical
output. The ancestor routes are evaluated on the honest raw preimage,
not by falsely identifying the ancestor subchart with the other final
tree output ports. Only the single global radius-conjugated inverse
enters the price. -/
theorem actual (r : Slots m n) (R : Radii n) (P : Program X n)
    (ω : Fin m→ℝ) (hω : ∀j,ω j≠0)
    (hMatch : ∀j,ω (label r j)=relativeRadius R j)
    (C : S≃S) (hPos : ∀y,(C y).1=y.1)
    (hW : weightsOk (scaled R P))
    (hChart : LipschitzWith 2 (chart (scaled R P)))
    (hInv : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) ω hω)
      LipschitzWith 2 ((L.symm.toEquiv.trans C).trans L.toEquiv).symm)
    (a' : Y) :
    let α := fun x : X=>selectArray r (C.symm (x,a')).2
    let ρ := fun x : X=>nativeRead R P (x,α x)
    LipschitzWith (8*(2+2*(n:NNReal))) ρ := by
  intro α ρ
  let D := scale (d:=d) ω hω
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr D
  let χ := (L.symm.toEquiv.trans C).trans L.toEquiv
  let f := fun x : X => (x,D a')
  let K := fun x : X=>selectPair r (χ.symm (f x))
  have hF : LipschitzWith 1 f := by
    simpa only [f,id_eq,max_eq_left (show (0:NNReal)≤1 from zero_le)] using
      (LipschitzWith.id : LipschitzWith 1 (id : X→X)).prodMk (LipschitzWith.const (D a'))
  have hSn : ‖selectPair (d:=d) r‖₊≤(1:NNReal) :=
    NNReal.coe_le_coe.mp (by exact_mod_cast (select_norm (d:=d) r))
  have hS : LipschitzWith 1 (selectPair (d:=d) r) :=
    (selectPair (d:=d) r).lipschitzWith.weaken hSn
  have hK : LipschitzWith 2 K := by
    have hI : LipschitzWith 2 χ.symm := hInv
    simpa only [K,Function.comp_def,mul_one,one_mul] using hS.comp (hI.comp hF)
  have hKval (x : X) : K x=(x,forward R (α x)) := by
    have hf' : L.symm (f x)=(x,a') := by
      change (x,D.symm (D a'))=(x,a')
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hp : (C.symm (x,a')).1=x := (hPos (C.symm (x,a'))).symm.trans
      (congrArg Prod.fst (C.apply_symm_apply (x,a')))
    change selectPair r (L (C.symm (L.symm (f x))))=_
    rw [hf']
    have ht := scale_pull r R ω hω hMatch (C.symm (x,a')).1 (C.symm (x,a')).2
    have he : selectPair r (L (C.symm (x,a')))=scalePair R (selectPair r (C.symm (x,a'))) := ht
    rw [he,select_pair]
    change ((C.symm (x,a')).1,forward R (α x))=_
    rw [hp]
  let P₀ := scaled R P
  let O := fun y : X×A=>observedArray P₀ y
  let V := fun y : Tape X n=>(splitCLM n y).2
  have hM : LipschitzWith 1 (packCLM (E:=X) n) :=
    (packCLM (E:=X) n).lipschitzWith.weaken (NNReal.coe_le_coe.mp (packCLM_norm_le (E:=X) n))
  have hSplit : LipschitzWith 1 (splitCLM (E:=X) n) :=
    (splitCLM (E:=X) n).lipschitzWith.weaken (NNReal.coe_le_coe.mp (splitCLM_norm_le (E:=X) n))
  have hV : LipschitzWith 1 V := by
    simpa only [V,Function.comp_def,one_mul] using
      (LipschitzWith.prod_snd (α:=X) (β:=A)).comp hSplit
  have hOEq : O=V ∘ chart P₀ ∘ ⇑(packCLM (E:=X) n) := by
    funext y
    change unpack (chart P₀ (pack y.1 y.2))=(splitCLM n (chart P₀ (packCLM n y))).2
    rw [packCLM_apply,split_second]
  have hO : LipschitzWith 2 O := by
    rw [hOEq]
    have ht : LipschitzWith 2 (chart P₀) := hChart
    simpa only [mul_one,one_mul,Function.comp_assoc] using hV.comp (ht.comp hM)
  let c : NNReal := 2+2*(n:NNReal)
  have ⟨hx,ha⟩ := generic_position_route_norm P₀ hW
  have hb := (routes_norm P₀ hW).1
  have hxL : LipschitzWith c (Lx P₀) := (Lx P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hx)
  have haL : LipschitzWith c (La P₀) := (La P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp ha)
  have hbL : LipschitzWith c (Lb P₀) := (Lb P₀).lipschitzWith.weaken (NNReal.coe_le_coe.mp hb)
  have hρ : ρ=(fun x : X=>Lx P₀ x+La P₀ (K x).2+Lb P₀ (O (K x))) := by
    funext x
    have hObs : O (K x)=forward R (observedArray P (x,α x)) := by
      change observedArray P₀ (K x)=_
      rw [hKval]
      exact observed_conjugate R P (x,α x)
    calc
      _=readInputs P₀ x (forward R (α x)) (forward R (observedArray P (x,α x))) :=
        VisitStackNativeReadAddress.routed_eq R P x (α x)
      _=Lx P₀ x+La P₀ (forward R (α x))+Lb P₀ (forward R (observedArray P (x,α x))) :=
        routed_exact P₀ _ _ _
      _=_ := by rw [hObs,hKval]
  rw [hρ]
  have hL := (hxL.add (haL.comp ((LipschitzWith.prod_snd (α:=X) (β:=A)).comp hK))).add
    (hbL.comp (hO.comp hK))
  have hBudget : c+c*(1*2)+c*(2*2)≤8*(2+2*(n:NNReal)) := by
    change c+c*(1*2)+c*(2*2)≤8*c
    calc
      _=7*c := by ring
      _≤_ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  simpa only [Function.comp_def] using hL.weaken hBudget

end
end ColdStartV13.VisitStackWholeTreeFrozenNativeRead
#print axioms ColdStartV13.VisitStackWholeTreeFrozenNativeRead.actual
