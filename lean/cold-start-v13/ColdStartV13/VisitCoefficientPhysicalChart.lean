import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitScheduledMarkTable
/-! Smoothness of the true chronological ancestral maps, via the actual
implicit table analytic root and local solves (not a smoothness axiom). -/
namespace ColdStartV13.VisitCoefficientPhysicalChart
open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitLocalAugmentedClockRows
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "J₀" => V (Bool×Fin d)
local notation "J" => V (Option Bool×Fin d)

theorem root_smooth (C : Data d) (i : Clock C.p) :
    ContDiff ℝ ω (fun z : J₀=>C.frame.rootSolve (projectBlock false z) (projectBlock true z) i) := by
  let weights := VisitInitialMarkedReadWeights.weights C.p 0
  have hW := VisitInitialMarkedReadWeights.weights_row C.p1 C.frame.q_pos
    (show C.q≤1 by nlinarith [C.frame.q_ceil]) (show (0:ℝ)∈Set.Icc 0 (1/2) by norm_num)
  have h := VisitInitialMarkedClock.scheduled_initial_read_rows_jets (B:=C.A) (K:=C.k) (s:=C.s) (by have := C.hA;omega) C.k16 rfl C.cut
    C.hk C.hU C.hsc C.hlip C.x₀ C.hmode weights hW (0:J₀) false (n:=1) (by decide)
  exact (contDiff_pi.mp h.1 (.inl i))

theorem local_smooth (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (j : Cube C.p) :
    ContDiff ℝ ω (fun z : J=>C.frame.localSolve r hr hr1 (r • projectBlock none z)
      (projectBlock (some false) z) (projectBlock (some true) z) j) := by
  have h := scheduled_augmented_clock_row_jets_with_smooth (B:=C.A) (K:=C.k) (s:=C.s) (by have := C.hA;omega) C.k16 rfl C.cut
    C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode false (0:X) (u:=0) (by norm_num) (0:J) none (n:=1) (by decide)
  have hs := (contDiff_pi.mp h.1 (.inl j))
  change ContDiff ℝ ω (fun z : J=>C.frame.localSolve r hr hr1 (0+r • projectBlock none z) (projectBlock (some false) z) (projectBlock (some true) z) j) at hs
  simpa only [zero_add] using hs

def three {Y : Type} (r : ℝ) (c W G : Y→X) (y : Y) : J :=
  includeBlock none (r⁻¹ • c y)+includeBlock (some false) (W y)+includeBlock (some true) (G y)
theorem three_read {Y : Type} {r : ℝ} (hr : 0<r) (c W G : Y→X) (y : Y) :
    r • projectBlock none (three r c W G y)=c y ∧
    projectBlock (some false) (three r c W G y)=W y ∧ projectBlock (some true) (three r c W G y)=G y := by
  have he : projectBlock none (three r c W G y) = r⁻¹ • c y := by
    ext i; simp [three,includeBlock_apply]
  rw [he,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  refine ⟨rfl,?_,?_⟩ <;> ext i <;> simp [three,includeBlock_apply]

theorem center_smooth (C : Data d) (x : X) (i : Clock C.p) (path : List (Clock C.p)) :
    ContDiff ℝ ω (center (H:=C.H) C.frame x i path) := by
  let R := reads C.p C.H d
  let T := ArraySpace (Total C.p C.H+1) d
  let K : T→L[ℝ]C.Y := keep
  induction path with
  | nil =>
    let inc := fun y : T=>includeBlock false x+includeBlock true (R.Z (K y))
    have hinc : ContDiff ℝ ω inc := contDiff_const.add
      ((includeBlock (ι:=Fin d) true).contDiff.comp (R.Z.contDiff.comp K.contDiff))
    have h := (root_smooth C i).comp hinc
    have hX (y : T) : projectBlock false (inc y)=x := by ext j;simp [inc,includeBlock_apply]
    have hZ (y : T) : projectBlock true (inc y)=R.Z (K y) := by ext j;simp [inc,includeBlock_apply]
    change ContDiff ℝ ω (fun y : T=>C.frame.rootSolve x (R.Z (K y)) i)
    simpa only [Function.comp_def,hX,hZ] using h
  | cons k l ih =>
    let r := radius C.q i l
    have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let c := center (H:=C.H) C.frame x i l
    let W := fun y : T=>R.W (nodePath i l) (K y)
    let G := fun y : T=>R.G (nodePath i l) (K y)
    have h3 : ContDiff ℝ ω (three r c W G) :=
      (((includeBlock (ι:=Fin d) (none : Option Bool)).contDiff.comp (ih.const_smul _)).add
        ((includeBlock (ι:=Fin d) (some false)).contDiff.comp ((R.W _).contDiff.comp K.contDiff))).add
        ((includeBlock (ι:=Fin d) (some true)).contDiff.comp ((R.G _).contDiff.comp K.contDiff))
    have h := (local_smooth C hr.1 hr.2 (outIndex k)).comp h3
    have hR := three_read hr.1 c W G
    change ContDiff ℝ ω (fun y : T=>C.frame.localSolve r hr.1 hr.2 (c y) (W y) (G y) (outIndex k))
    change ContDiff ℝ ω (fun y : T=>C.frame.localSolve r hr.1 hr.2 (r • projectBlock none (three r c W G y)) (projectBlock (some false) (three r c W G y)) (projectBlock (some true) (three r c W G y)) (outIndex k)) at h
    convert h using 1
    funext y
    rw [(three_read hr.1 c W G y).1,(three_read hr.1 c W G y).2.1,(three_read hr.1 c W G y).2.2]
end
end ColdStartV13.VisitCoefficientPhysicalChart
#print axioms ColdStartV13.VisitCoefficientPhysicalChart.center_smooth
