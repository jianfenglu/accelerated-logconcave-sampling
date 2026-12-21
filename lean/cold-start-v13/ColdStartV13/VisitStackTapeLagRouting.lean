import ColdStartV13.VisitStackObservedLagSum
import ColdStartV13.VisitStackLocalLagLift
import ColdStartV13.VisitStackTapeIso

namespace ColdStartV13.VisitStackTapeLagRouting
open ContinuousLinearMap
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackLocalLagLift
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

/-- The exact observed read of a chronological tape, not its raw fibers. -/
def read (P : Program E n) : Tape E n→L[ℝ]Reads E n :=
  (outRead P).comp ((tapeIso (E:=E) n).symm.toContinuousLinearMap)

theorem read_eq (P : Program E n) (y : Tape E n) :
    read P y=readInputs P (splitCLM n y).1 (splitCLM n y).2 (splitCLM n y).2 :=
  outRead_eq P ((tapeIso n).symm y)

theorem root_read (t : ℝ) (f : E×E→E) (y : E×E) :
    read (.root t f) y=y := by
  exact (read_eq (n:=0) (.root t f) (show Tape E 0 from y)).trans rfl

/-- Appending a block does not change any read of an earlier
observed ancestor; its new triple is the actual center and pair. -/
theorem append_read (P : Program E n) (a b : ℝ) (f : E×(E×E)→E×E) (y : Tape E (n+1)) :
    read (.block P a b f) y=(read P y.1,(center P y.1,y.2)) := by
  rw [read_eq,read_eq]
  change (readInputs P (splitCLM n y.1).1 (splitCLM n y.1).2 (splitCLM n y.1).2,
    (center P (pack (splitCLM n y.1).1 (splitCLM n y.1).2),y.2))=_
  rw [pack_split]

def tapePart (i : ReadIdx n) (v : Tape E n) : Tape E n :=
  tapeIso n (part i ((tapeIso n).symm v))

theorem prefix_insert (i : ReadIdx n) (v : Tape E (n+1)) :
    tapePart (n:=n+1) (.inl i) v=(tapePart i v.1,0) := rfl

theorem center_insert (v : Tape E (n+1)) : tapePart (n:=n+1) (.inr none) v=0 := by
  change tapeIso (n+1) (0:(E×Array E (n+1)))=0
  rw [map_zero]

theorem local_insert_W (v : Tape E (n+1)) :
    tapePart (n:=n+1) (.inr (some false)) v=(0,(v.2.1,0)) := by
  change (packCLM n (0:(E×Array E n)),(v.2.1,0))=_
  rw [map_zero]

theorem local_insert_G (v : Tape E (n+1)) :
    tapePart (n:=n+1) (.inr (some true)) v=(0,(0,v.2.2)) := by
  change (packCLM n (0:(E×Array E n)),(0,v.2.2))=_
  rw [map_zero]

def outLocal (P : Program E n) (y : Tape E (n+1)) : E×(E×E) :=
  (center P y.1,y.2)

theorem input_local (P : Program E n) (c : Tape E n≃Tape E n)
    (e : E→(E×E)≃(E×E)) (y : Tape E (n+1)) :
    (VisitStackLocalLagLift.chart e).symm (outLocal P y)=
      (center P y.1,((extend c (center P) e).symm y).2) := rfl

/-- At fixed observed ancestors the inverse derivative on the
prefix is precisely the inverse prefix derivative. This identifies
the source-score coboundary before any expectation is taken. -/
theorem inverse_prefix (P : Program E n) (c : Tape E n≃Tape E n)
    (e : E→(E×E)≃(E×E)) (y v : Tape E (n+1))
    (hc : DifferentiableAt ℝ c.symm y.1)
    (hInv : DifferentiableAt ℝ (extend c (center P) e).symm y) :
    (fderiv ℝ (extend c (center P) e).symm y v).1=fderiv ℝ c.symm y.1 v.1 := by
  let fst := ContinuousLinearMap.fst ℝ (Tape E n) (E×E)
  have hF : HasFDerivAt Prod.fst fst y := fst.hasFDerivAt
  have hG := (fst.hasFDerivAt.comp y hInv.hasFDerivAt).fderiv
  have hH := (hc.hasFDerivAt.comp y hF).fderiv
  have he : (fst ∘ (extend c (center P) e).symm)=(c.symm ∘ Prod.fst) := rfl
  have hu := congrArg (fun G : Tape E (n+1)→Tape E n=>fderiv ℝ G y) he
  exact congrArg (fun L : Tape E (n+1)→L[ℝ]Tape E n=>L v) (hG.symm.trans (hu.trans hH))
def centerTape (P : Program E n) : Tape E n→L[ℝ]E :=
  (Center P).comp ((tapeIso (E:=E) n).symm.toContinuousLinearMap)

theorem centerTape_eq (P : Program E n) (y : Tape E n) : centerTape P y=center P y := by
  change Center P ((splitCLM n y).1,(splitCLM n y).2)=_
  rw [center_eq,pack_split]

def localOutCLM (P : Program E n) : Tape E (n+1)→L[ℝ](E×(E×E)) :=
  ((centerTape P).comp (ContinuousLinearMap.fst ℝ (Tape E n) (E×E))).prod
    (ContinuousLinearMap.snd ℝ (Tape E n) (E×E))

theorem localOut_eq (P : Program E n) (y : Tape E (n+1)) :
    localOutCLM P y=outLocal P y := Prod.ext (centerTape_eq P y.1) rfl

/-- In the real last block, composing the physical row's inverse
with its directly observed triple produces exactly the last
coordinate of the native inverse chart. Same actual earlier center. -/
theorem inverse_last (P : Program E n) (c : Tape E n≃Tape E n)
    (e : E→(E×E)≃(E×E)) (y v : Tape E (n+1))
    (hInv : DifferentiableAt ℝ (extend c (center P) e).symm y)
    (hRow : DifferentiableAt ℝ ((VisitStackLocalLagLift.chart e).symm ∘ localOutCLM P) y) :
    (fderiv ℝ ((VisitStackLocalLagLift.chart e).symm ∘ localOutCLM P) y v).2 =
      (fderiv ℝ (extend c (center P) e).symm y v).2 := by
  let s₁ := ContinuousLinearMap.snd ℝ E (E×E)
  let s₂ := ContinuousLinearMap.snd ℝ (Tape E n) (E×E)
  have hA := (s₁.hasFDerivAt.comp y hRow.hasFDerivAt).fderiv
  have hB := (s₂.hasFDerivAt.comp y hInv.hasFDerivAt).fderiv
  have he : (s₁ ∘ (VisitStackLocalLagLift.chart e).symm ∘ localOutCLM P)=
      (s₂ ∘ (extend c (center P) e).symm) := by
    funext w
    change ((VisitStackLocalLagLift.chart e).symm (localOutCLM P w)).2=
      ((extend c (center P) e).symm w).2
    rw [localOut_eq, input_local]
  rw [he] at hA
  exact congrArg (fun L => L v) (hA.symm.trans hB)

end
end ColdStartV13.VisitStackTapeLagRouting
#print axioms ColdStartV13.VisitStackTapeLagRouting.append_read
#print axioms ColdStartV13.VisitStackTapeLagRouting.prefix_insert
#print axioms ColdStartV13.VisitStackTapeLagRouting.inverse_prefix

#print axioms ColdStartV13.VisitStackTapeLagRouting.inverse_last
