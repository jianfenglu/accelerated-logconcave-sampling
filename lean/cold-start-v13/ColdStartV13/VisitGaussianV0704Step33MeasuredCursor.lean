import ColdStartV13.VisitGaussianV0704Step32HistoryReplay
import ColdStartV13.VisitGaussianV0704NativeCursorPrice
import ColdStartV13.VisitGaussianV0704NativeFamily
import ColdStartV13.VisitGaussianV0704Step30ParentReplay

namespace ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitGaussianOffTreeEndG ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianPhysicalReplayW
open ColdStartV13.VisitGaussianV0704Step09Chronology (A rootDraw)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests ColdStartV13.VisitGaussianV0704Step30ParentReplay
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct ColdStartV13.VisitGaussianV0704Step32HistoryReplay
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.ComparisonPhysicalDraws (readBlock rootSlot)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- A true entering state from exposed ancestors, with its still
untouched native output/reference source. It stores no future
private packet and no independence hypothesis for a fitted value. -/
structure Cursor (C : Data d) (b k : ℕ) (cfg : Config C.p d) (past : List (Slot C.p)) where
  state : Hist C past→State C.p d
  family : Family C b k cfg state
  consistent : ∀h,Consistent C (state h)
  owned : Ownership C k cfg past

def actual {C : Data d} {b k : ℕ} {cfg : Config C.p d} {past : List (Slot C.p)}
    (U : Cursor C b k cfg past) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (w : Realization d) : State C.p d :=
  U.state (entry C P t g₁ g₂ past w)

def root (C : Data d) (X : E) (i : Clock C.p) :
    Cursor C 0 (C.k/2-1) (initialCfg .physical 0 0 i) [] := by
  let Z := fun h:Hist C []=>rootDraw C h.1
  have hZ : Measurable Z :=
    (readBlock (rootSlot C.p (C.k/2))).continuous.measurable.comp measurable_fst
  exact ⟨fun h=>initial C .physical X (Z h) i,
    VisitGaussianV0704Step02PhysicalHistory.root C X Z hZ i,
    fun h=>VisitGaussianOffTreeStoredForces.root C .physical X (Z h) i,empty C _ _⟩

theorem root_actual (C : Data d) (X P : E) (i : Clock C.p) (t : ℕ) (g₁ g₂ : ℝ)
    (w : Realization d) :
    actual (root C X i) P t g₁ g₂ w=initial C .physical X (CRoot C P t g₁ g₂ w) i := rfl

private theorem family_pull {C : Data d} {b k : ℕ} {cfg : Config C.p d}
    {H T : Type*} [MeasurableSpace H] [MeasurableSpace T] {s : H→State C.p d}
    (F : Family C b k cfg s) {f : T→H} (hf : Measurable f) : Family C b k cfg (s ∘ f) :=
  ⟨F.ready,(fun y=>F.live (f y)),(fun y=>F.layout (f y)),F.y.comp hf,
    (fun a=>(F.loaded a).comp hf),(fun a=>(F.force a).comp hf)⟩

/-- The actual reference moves to its saved original state with
exactly the same ancestor coordinates: it has not evaluated its own
private subtree or even the caller's subsequent fit. -/
theorem reference (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    {b k : ℕ} {cfg : Config C.p d} {past : List (Slot C.p)}
    (U : Cursor C b (k+1) cfg past) (j : Ref cfg) :
    ∃ cfg',∃ V : Cursor C (b+1) k cfg' past,
      referCfg cfg (rowAt cfg j).1=some cfg' ∧ cfg'.task=.auxiliary ∧
      ∀ h,VisitGaussianOffTreeCompareVisit.reference (U.state h) (rowAt cfg j).1=some (V.state h) := by
  obtain ⟨cfg',s,hc,hs,F,ht,_,_,_⟩:=VisitGaussianOffTreeReferenceIH.actual C B k
    (VisitGaussianOffTreeAuxSuccessor.all C B bank k) U.state U.family U.consistent j
  let n : State C.p d := ⟨cfg,fun _=>0⟩
  let v : State C.p d := ⟨cfg',fun _=>0⟩
  have hr : VisitGaussianOffTreeCompareVisit.reference n (rowAt cfg j).1=some v := by
    simp only [VisitGaussianOffTreeCompareVisit.reference,n,v,hc,Option.map_some]
  have H : Ownership C k cfg' past :=
    through_reference C (s:=n) (s':=v) U.owned (rowAt cfg j) (List.get_mem _ _) hr
  let V : Cursor C (b+1) k cfg' past :=
    ⟨s,F,(fun h=>reference_consistent C (U.consistent h) _ (hs h)),H⟩
  exact ⟨cfg',V,hc,ht,hs⟩

set_option maxHeartbeats 440000 in
/-- An output cursor reveals exactly its parent's used packet, then
solves exactly its actual numerical table before entering the child.
The statement proves pointwise equality of whole State, not only of
the law of its entering center. -/
theorem output (C : Data d) (B : ClockBank d) (bank : GenuineBank C B)
    {b k : ℕ} {cfg : Config C.p d} {past : List (Slot C.p)}
    (U : Cursor C b (k+1) cfg past) (i : Clock C.p) (hi : i∈outputClocks C.p cfg.task) :
    let extra := paidHere C k cfg
    let cfg' := outputCfg cfg (gridRows C.q C.L cfg 0 0) i
    ∃ V : Cursor C (b+1) k cfg' (past++extra),
      ∀ P t g₁ g₂ w,
      let s := actual U P t g₁ g₂ w
      let hv := valid C (U.family.live (entry C P t g₁ g₂ past w))
      actual V P t g₁ g₂ w=advance C s hv (step C B (CNoise C P t g₁ g₂ w) k s) i := by
  intro extra cfg'
  let s := U.state ∘ before C past extra
  have F : Family C b (k+1) cfg s := family_pull U.family (before_measurable C past extra)
  have hCons : ∀h,Consistent C (s h) := fun h=>U.consistent (before C past extra h)
  let u := fun h=>step C B (restored C (past++extra) h) k (s h)
  have hM := clock_measurable C B bank s F hCons
  let rebuilt := fun h=>advance C (s h) (valid C (F.live h))
    ⟨restore C (s h) (u h).W,(u h).W,(u h).G⟩ i
  have hOut : Family C (b+1) k cfg' rebuilt ∧ ∀ h,Consistent C (rebuilt h) :=
    VisitGaussianV0704Step02PhysicalHistory.output C F hCons
      (fun h=>(u h).W) (fun h=>(u h).G) hM.1 hM.2 i
  let child := fun h=>advance C (s h) (valid C (F.live h)) (u h) i
  have hEq : rebuilt=child := by
    funext h
    have hR : restore C (s h) (u h).W=(u h).S :=
      restore_normalized C (s h) (valid C (F.live h)) (u h).S
    have e : (⟨restore C (s h) (u h).W,(u h).W,(u h).G⟩ : Step d)=u h :=
      congrArg (fun S : E=>(⟨S,(u h).W,(u h).G⟩ : Step d)) hR
    exact congrArg (fun v=>advance C (s h) (valid C (F.live h)) v i) e
  rw [hEq] at hOut
  let V : Cursor C (b+1) k cfg' (past++extra) :=
    ⟨child,hOut.1,hOut.2,through_output C U.owned U.family.ready i hi⟩
  refine ⟨V,?_⟩
  intro P t g₁ g₂ w
  let h:=entry C P t g₁ g₂ (past++extra) w
  have hS : s h=actual U P t g₁ g₂ w :=
    congrArg U.state (before_entry C P t g₁ g₂ past extra w)
  have hLocal : u h=step C B (CNoise C P t g₁ g₂ w) k (s h) :=
    same_step C B _ _ k (s h) (F.layout h)
      (physical C P t g₁ g₂ (past++extra) w) (fun a ha=>
        revealed C P t g₁ g₂ (past++extra) w a (List.mem_append_right _ ha))
  change advance C (s h) _ (u h) i=_
  rw [hLocal]
  have tr (s₀ s₁ : State C.p d) (e : s₀=s₁)
      (h₀ : ColdStartV13.VisitGaussianOffTreeSolve.Valid C s₀.cfg.row.radius (radiusRatio C s₀) s₀.cfg.row.speed)
      (h₁ : ColdStartV13.VisitGaussianOffTreeSolve.Valid C s₁.cfg.row.radius (radiusRatio C s₁) s₁.cfg.row.speed) :
      advance C s₀ h₀ (step C B (CNoise C P t g₁ g₂ w) k s₀) i =
      advance C s₁ h₁ (step C B (CNoise C P t g₁ g₂ w) k s₁) i := by
    subst s₁
    rfl
  exact tr _ _ hS _ _

/-- Original priced residual at the actual cursor. Its raw topological
history split is now proved by coordinates, rather than assumed as an
extra caller-side probabilistic condition. -/
theorem price (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (p : ℕ) (cost : Priced.{0} C B p)
    {b k : ℕ} {cfg : Config C.p d} {past : List (Slot C.p)}
    (U : Cursor C b (k+1) cfg past) (aux : cfg.task=.auxiliary)
    (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let hv := valid C U.family.ready
    let δ := cfg.row.speed
    let r := cfg.row.radius
    let R := VisitScales.R C.q (r*δ)
    let f := fun w : Realization d=>
      let s := actual U P t g₁ g₂ w
      let a := step C B (CNoise C P t g₁ g₂ w) k s
      δ⁻¹ • ((B r R δ (center s) 1 (a.W,a.G)).2-fitG C hv (center s) (a.W,a.G))
    MemLp f 2 (baseMeasure d) ∧ rms (baseMeasure d) f≤((base C)⁻¹)^p :=
  VisitGaussianV0704NativeCursorPrice.actual C B bank p cost
    U.state U.family U.consistent U.owned aux P t g₁ g₂

end
end ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
#print axioms ColdStartV13.VisitGaussianV0704Step33MeasuredCursor.output
#print axioms ColdStartV13.VisitGaussianV0704Step33MeasuredCursor.price
