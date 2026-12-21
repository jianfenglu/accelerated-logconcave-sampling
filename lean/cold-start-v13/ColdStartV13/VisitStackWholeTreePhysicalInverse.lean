import ColdStartV13.VisitStackWholeTreeScaledDisplacement
import ColdStartV13.VisitStackWholeTreeScaledInverse

namespace ColdStartV13.VisitStackWholeTreePhysicalInverse
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackWholeTreeScaledDisplacement (row_lip)
open ColdStartV13.VisitStackWholeTreeScaledInverse (array_lip)
open scoped NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "S" => State d m

/-- Exactly the native first-path data needed for one physical row:
no derivative of the complete stack or scaled inverse is a premise. -/
structure Row (C : S≃S) (s : Fin m→ℝ) (k : Fin m) (B : NNReal) where
  n : ℕ
  slots : Slots m n
  distinct : slots.rows.Nodup
  R : Radii n
  P : Program X n
  e : X×Array X n≃X×Array X n
  idx : Idx n
  tagged : label slots idx=k
  keeps_x : ∀u,(e u).1=u.1
  fitted : ∀u,(e u).2=observedArray P u
  same_row : ∀y,readBlock (label slots idx) (C y).2=
    readBlock (label slots idx) (fullFor slots distinct e y).2
  same_radius : ∀i,s (label slots i)=relativeRadius R i
  mixed : LipschitzWith B (mixedDisp R P)

/-- Native first-path inputs yield the actual full first stack
derivative and its inverse in exactly the original global radius
coordinates. The inactive block identity is pointwise, not an estimate. -/
theorem actual (C : S≃S) (hC : ∀ y,(C y).1=y.1)
    (s : Fin m→ℝ) (hs : ∀k,s k≠0) (hs₁ : ∀k,|s k|≤1)
    (active : Fin m→Prop) {B : NNReal} (hB : ((((m:NNReal)+1)*B):ℝ)≤1/2)
    (hPhysical : ∀k,active k→Nonempty (Row C s k B))
    (hOff : ∀k,¬active k→∀ y,readBlock k (C y).2=readBlock k y.2) :
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) s hs)
    let C₀ := (L.symm.toEquiv.trans C).trans L.toEquiv
    (∀ v : S,‖fderiv ℝ (fun w : S=>(C (L.symm w)).2-(L.symm w).2) v‖≤
      ((((m:NNReal)+1)*B):ℝ)) ∧ LipschitzWith 2 C₀.symm := by
  classical
  intro L C₀
  let f : S→Y := fun w=>(C (L.symm w)).2-(L.symm w).2
  have hRows (k : Fin m) : LipschitzWith B (fun y=>readBlock k (f y)) := by
    by_cases hk : active k
    · let W := Classical.choice (hPhysical k hk)
      have hL := row_lip W.slots W.distinct W.R W.P W.e W.keeps_x W.fitted
        C W.idx W.same_row s hs W.same_radius W.mixed
      have hEq : (fun y=>readBlock k (f y))=(fun y=>readBlock (label W.slots W.idx) (f y)) := by
        funext y
        rw [W.tagged]
      rw [hEq]
      exact hL
    · have hEq : (fun y=>readBlock k (f y))=(fun _ : S=>(0:X)) := by
        funext y
        change readBlock k ((C (L.symm y)).2-(L.symm y).2)=0
        rw [map_sub,hOff k hk,sub_self]
      rw [hEq]
      exact (LipschitzWith.const (0:X)).weaken zero_le
  have hFull := array_lip f hRows
  exact ⟨fun v=>norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=v) hFull,
    VisitStackWholeTreeScaledInverse.actual C hC s hs hs₁ hB hRows⟩

end
end ColdStartV13.VisitStackWholeTreePhysicalInverse
#print axioms ColdStartV13.VisitStackWholeTreePhysicalInverse.actual
