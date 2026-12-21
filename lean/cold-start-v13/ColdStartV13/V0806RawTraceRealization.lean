import ColdStartV13.VisitTerminalRealizeInput

/-! Deterministic realizability of a whole ancestral tape, with both original
physical gain coefficients fixed. Each extension uses its own strictly later
level; the proof makes no independence or change-of-law assertion. -/
namespace ColdStartV13.V0806RawTraceRealization
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeTraceRead (Slots)
open ColdStartV13.VisitNativeTraceReinsertion (write)
noncomputable section

variable {p h d : ℕ}

theorem gather_surj (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    Function.Surjective (gather (d:=d) i hi l hl) := by
  classical
  induction l with
  | nil =>
    intro y
    exact ⟨(y,fun _=>0),rfl⟩
  | cons j l ih =>
    have hlt : l.length<h := Nat.lt_of_succ_le hl
    intro y
    obtain ⟨x,hx⟩ := ih hlt.le y.1
    let w := atNode i hi l hlt
    let v : B p h d := (x.1,Function.update x.2 w y.2)
    have hpre : earlier level l.length v=earlier level l.length x := by
      refine Prod.ext rfl ?_
      funext n
      by_cases he : n=w
      · subst n
        have hw : level w=l.length := rfl
        simp only [earlier,hw,lt_irrefl,ite_false]
      · simp only [earlier,v,Function.update_of_ne he]
    refine ⟨v,Prod.ext ?_ ?_⟩
    · exact (gather_earlier i hi l hlt.le l.length le_rfl v).symm.trans
        ((congrArg (gather i hi l hlt.le) hpre).trans
          ((gather_earlier i hi l hlt.le l.length le_rfl x).trans hx))
    · exact Function.update_self w y.2 x.2

/-- Every raw chronological trace has a literal physical input realization
with the specified retained draws. -/
theorem trace_surj (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h)
    (a b : ℝ) : Function.Surjective (fun z : Input p (h+1) d=>rawTrace a b i z l) := by
  intro y
  obtain ⟨x,hx⟩ := gather_surj i hi l hl y
  let z := VisitTerminalRealizeInput.draw a b x
  refine ⟨z,(gather_source i hi l hl a b z).symm.trans ?_⟩
  exact (congrArg (gather i hi l hl) (VisitTerminalRealizeInput.realized a b x)).trans hx

theorem input_pair (i j : Clock p) (l : List (Clock p)) (hl : l.length+1≤h)
    (a b : ℝ) (z : Input p (h+1) d) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    rawTrace a b i z (j::l)=(rawTrace a b i z l,actualW w z,actualG a b w z) := by
  intro w
  simp only [rawTrace,actualW,actualG,show rayPath w=l from rayPath_rayAt _ _ _]; rfl

/-- Equality on physical observations at a single gain pair identifies a
chart on the entire ancestral tape, not just almost everywhere on a law. -/
theorem unique_chart (i j : Clock p) (hi : i∈rootIndices p) (l : List (Clock p))
    (hl : l.length+1≤h) (a b : ℝ) (F : Input p (h+1) d→Tape (Space d) (l.length+1))
    (e c : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1))
    (he : ∀z,let w := rayAt i l (Nat.le_of_succ_le hl)
      e (rawTrace a b i z l,actualW w z,actualG a b w z)=F z)
    (hc : ∀z,let w := rayAt i l (Nat.le_of_succ_le hl)
      c (rawTrace a b i z l,actualW w z,actualG a b w z)=F z) : e=c := by
  apply Equiv.ext
  intro v
  obtain ⟨z,hz⟩ := trace_surj (d:=d) i hi (j::l) hl a b v
  change rawTrace a b i z (j::l)=v at hz
  rw [input_pair i j l hl a b z] at hz
  rw [←hz]
  exact (he z).trans (hc z).symm

/-- The same raw-input comparison determines the global physical chart
when it is made at every unchanged complement. In particular it applies
to independently constructed ambient equivalences, not just to two
equivalences which are a priori extensions of the same smaller tape. -/
theorem unique_ambient_chart {m : ℕ} (i j : Clock p) (hi : i∈rootIndices p)
    (l : List (Clock p)) (hl : l.length+1≤h) (a b : ℝ)
    (r : Slots m (l.length+1))
    (E C : (Space d×ArraySpace m d)≃(Space d×ArraySpace m d))
    (hEq : ∀ (z : Input p (h+1) d) (y : Space d×ArraySpace m d),
      E (write r y (rawTrace a b i z (j::l))) =
        C (write r y (rawTrace a b i z (j::l)))) :
    E=C := by
  apply Equiv.ext
  intro y
  obtain ⟨z,hz⟩ := trace_surj (d:=d) i hi (j::l) hl a b (r.pack y)
  change rawTrace a b i z (j::l)=r.pack y at hz
  have h := hEq z y
  rw [hz] at h
  simpa only [write,sub_self,map_zero,add_zero] using h

#print axioms gather_surj
#print axioms trace_surj
#print axioms unique_chart
#print axioms unique_ambient_chart
end
end ColdStartV13.V0806RawTraceRealization
