import ColdStartV13.VisitStackAuxiliaryBPNativeDisplacement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

namespace ColdStartV13.VisitStackAuxiliaryBPNativeTelescope
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack
open scoped BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "T" => State d (M p h)
local notation "S" => B p h d

/-- Root plus all local rows in the true preshear chart. The raw
covector is a single differential, and its displacement correction
cancels across the literal selected labels by the true native
inverse. There is no extra term on an unselected/spare coordinate. -/
theorem actual (E : S≃S) (hX : ∀x,(E x).1.1=x.1.1)
    (raw obs j₀ : T→ℝ) (j : N p h→T→ℝ) (y : T)
    (hI : DifferentiableAt ℝ (native E).symm y)
    (hR : DifferentiableAt ℝ raw ((native E).symm y))
    (hO : DifferentiableAt ℝ obs y)
    (h₀ : DifferentiableAt ℝ j₀ y) (hi : ∀i,DifferentiableAt ℝ (j i) y)
    (hLog : (fun z=>obs z-raw ((native E).symm z))=fun z=>j₀ z+∑i,j i z)
    (m₀ : T→ℝ) (m : N p h→T→ℝ)
    (hD₀ : ∀v,
      let P := pack p h d (v-fderiv ℝ (native E).symm y v)
      fderiv ℝ j₀ y v=m₀ v+
        fderiv ℝ raw ((native E).symm y) (0,(lift (basis (slot none))) P.1.2))
    (hD : ∀i v,
      let P := pack p h d (v-fderiv ℝ (native E).symm y v)
      fderiv ℝ (j i) y v=m i v+
        fderiv ℝ raw ((native E).symm y) (0,
          (lift (basis (slot (some (.inl i))))) (P.2 i).1+
          (lift (basis (slot (some (.inr i))))) (P.2 i).2)) :
    ∀v,fderiv ℝ obs y v-fderiv ℝ raw ((native E).symm y) v=m₀ v+∑i,m i v := by
  intro v
  let Q := fderiv ℝ raw ((native E).symm y)
  let D := fderiv ℝ (native E).symm y
  let w := v-D v
  let P := pack p h d w
  let R (i : N p h) := (lift (basis (slot (some (.inl i))))) (P.2 i).1+
      (lift (basis (slot (some (.inr i))))) (P.2 i).2
  let R₀ : A := lift (basis (slot (none : Ix p h))) P.1.2
  have ⟨hx,hw⟩ := VisitStackAuxiliaryBPNativeDisplacement.partition E hX y v hI
  have hParts : (0,R₀)+∑i:N p h,((0:X),R i)=w := by
    apply Prod.ext
    · change 0+(ContinuousLinearMap.fst ℝ X A) (∑i:N p h,((0:X),R i))=w.1
      rw [map_sum,hx]
      simp
    · change R₀+(ContinuousLinearMap.snd ℝ X A) (∑i:N p h,((0:X),R i))=w.2
      rw [map_sum]
      exact hw.symm
  have hs : DifferentiableAt ℝ (fun z=>∑i,j i z) y := DifferentiableAt.fun_sum (fun i _=>hi i)
  have hh := congrArg (fun f : T→ℝ=>fderiv ℝ f y v) hLog
  change fderiv ℝ (obs-raw ∘ ⇑(native E).symm) y v=
    fderiv ℝ (j₀+(fun z=>∑i,j i z)) y v at hh
  rw [fderiv_sub hO (hR.comp y hI),fderiv_comp y hR hI,fderiv_add h₀ hs,
    fderiv_fun_sum (fun i _=>hi i)] at hh
  simp only [_root_.sub_apply,_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply] at hh
  rw [hD₀ v] at hh
  simp_rw [hD] at hh
  change fderiv ℝ obs y v-Q (D v)=m₀ v+Q (0,R₀)+∑i,(m i v+Q (0,R i)) at hh
  rw [Finset.sum_add_distrib,←map_sum] at hh
  have hQ : Q (0,R₀)+Q (∑i:N p h,((0:X),R i))=Q v-Q (D v) := by
    rw [←map_add,hParts,show w=v-D v from rfl,map_sub]
  linarith only [hh,hQ]

end
end ColdStartV13.VisitStackAuxiliaryBPNativeTelescope
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeTelescope.actual
