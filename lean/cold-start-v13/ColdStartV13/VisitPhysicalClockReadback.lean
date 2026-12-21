import ColdStartV13.VisitScheduledPhysicalScore
namespace ColdStartV13.VisitPhysicalClockReadback
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.VisitPhysicalChartInverse
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.ClockActualFittedWeightedBanks ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitInitialMarkedReadWeights
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d p : ℕ} {q L r : ℝ}
omit [DecidableEq ι] in
theorem project_chart {B : Type} [Fintype B] [DecidableEq B] (b j : B) (r : ℝ) (base : V (B×ι))
    (P : V (B×ι)→V (B×ι)) (y : V (B×ι)) :
    projectBlock j (chart b r base P y)=projectBlock j base+
      (if j=b then r else 1) • projectBlock j (C b r⁻¹ (y-base)+P (C b r⁻¹ (y-base))) := by
  ext i
  change base (j,i)+(C b r _) (j,i)=_+_
  rw [C_apply]
  rfl

omit [DecidableEq ι] in
theorem project_else {B : Type} [Fintype B] [DecidableEq B] (b j : B) (h : b≠j) (v : V ι) :
    projectBlock b (includeBlock j v)=0 := by
  ext i
  simp [projectBlock_apply,includeBlock_apply,h]

omit [DecidableEq ι] in
theorem local_physical_readback (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (y : Joint ι) :
    let A₀ := WithLp.toLp 2 (projectBlock (some false) y,projectBlock (some true) y)
    let θ := localClock terminal F hr hr1 (projectBlock none y) u A₀
    let P := fittedCorrection terminal F hr hr1 x u
    let z := chart none r (includeBlock none x) P y
    projectBlock none z=projectBlock none y ∧ projectBlock (some false) z=θ.fst ∧ projectBlock (some true) z=θ.snd := by
  intro A₀ θ P z
  let v := C none r⁻¹ (y-includeBlock none x)
  have ce : x+r • projectBlock none v=projectBlock none y := by
    ext i
    change x i+r*(C none r⁻¹ (y-includeBlock none x)) (none,i)=_
    rw [C_apply]
    simp [includeBlock_apply,projectBlock_apply]
    field_simp
    ring
  have be (b : Bool) : projectBlock (some b) v=projectBlock (some b) y := by
    ext i
    change (C none r⁻¹ (y-includeBlock none x)) (some b,i)=_
    rw [C_apply]
    simp
  have pe : P v=includeBlock (some false) (θ.fst-A₀.fst)+includeBlock (some true) (θ.snd-A₀.snd) := by
    dsimp only [P,fittedCorrection]
    rw [ce,be false,be true]
  have re (j : Option Bool) : projectBlock j z=projectBlock j (includeBlock none x)+
      (if j=none then r else 1) • (projectBlock j v+projectBlock j (P v)) := by
    rw [←map_add]
    exact project_chart none j r _ P y
  constructor
  · rw [re,pe,map_add,project_else none (some false) (by decide),project_else none (some true) (by decide)]
    simpa using ce
  constructor
  · rw [re,pe,map_add,project_else (some false) none (by decide),project_else (some false) (some true) (by decide),project_includeBlock,be]
    simp [A₀]
  · rw [re,pe,map_add,project_else (some true) none (by decide),project_else (some true) (some false) (by decide),project_includeBlock,be]
    simp [A₀]

omit [DecidableEq ι] in
theorem initial_physical_readback (F : Frame p q L (V ι)) (t : ℝ) (y : VisitInitialMarkedClock.Joint ι) :
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let z := chart false 1 0 P y
    projectBlock false z=projectBlock false y ∧ projectBlock true z=initialB F (identityReads p (V ι)) (2*t)
      (projectBlock false y,projectBlock true y) := by
  intro P z
  have he : z=y+P y := by dsimp [z,chart];simp [C_one]
  rw [he]
  rw [map_add,map_add]
  change _+projectBlock false (includeBlock true _)=_ ∧ _+projectBlock true (includeBlock true _)=_
  rw [project_else false true (by decide),project_includeBlock,add_zero]
  refine ⟨rfl,?_⟩
  exact add_sub_cancel _ _

end
end ColdStartV13.VisitPhysicalClockReadback
#print axioms ColdStartV13.VisitPhysicalClockReadback.local_physical_readback
#print axioms ColdStartV13.VisitPhysicalClockReadback.initial_physical_readback
