import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeChronologicalBridge

/-! Exact coordinates for the frozen B2 test on a sparse, fitted
chronological chart. The observed array is fixed in the ambient
coordinates, and its sole selected radius scaling is proved, not part
of the hypotheses. The scaled selected chart may be the output of
VisitStackScaledObservedRead.scheduled_read. -/
namespace ColdStartV13.V0808GainB2SelectedScheduledRead
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.ComparisonPhysicalDraws
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 720000
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "S" => State d m
local notation "Y" => ArraySpace m d
local notation "T" => Tape X n

/-- Interpret the same originally selected tape chart in (x,A) coordinates. -/
def native (e : T≃T) : X×A≃X×A :=
  (tapeIso (E:=X) n).toEquiv.trans (e.trans (tapeIso (E:=X) n).symm.toEquiv)

theorem chart_eq_full (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) :
    VisitNativeTraceReinsertion.chart r hr e=fullFor r hr (native e) := by
  unfold fullFor
  apply congrArg (VisitNativeTraceReinsertion.chart r hr)
  apply Equiv.ext
  intro a
  let τ := tapeIso (E:=X) n
  change e a=τ (τ.symm (e (τ (τ.symm a))))
  rw [τ.apply_symm_apply,τ.apply_symm_apply]

theorem native_readout (P : Program X n) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v) (x : X) (a : A) :
    native e (x,a)=(x,observedArray P (x,a)) := by
  let τ := tapeIso (E:=X) n
  change τ.symm (e (packCLM n (x,a)))=_
  rw [packCLM_apply,he,packed_chart_split]
  exact split_pack n _ _

private theorem unpack_scale' (R : Radii n) (v : T) :
    unpack (scaleTape R v)=forward R (unpack v) := by
  induction R with
  | root => rfl
  | append R r hr ih =>
    change (unpack (scaleTape R v.1),r • v.2)=(forward R (unpack v.1),r • v.2)
    rw [ih]

/-- Literal radius conjugacy, with no inverse smallest-radius norm. -/
theorem observed_scale (R : Radii n) (P : Program X n) (x : X) (a : A) :
    observedArray (scaled R P) (x,forward R a)=forward R (observedArray P (x,a)) := by
  change unpack (VisitStackScaledPath.chart (scaled R P) (pack x (forward R a)))=
    forward R (unpack (VisitStackScaledPath.chart P (pack x a)))
  rw [pack_forward,(center_and_chart_conjugate R P).2,unpack_scale']

/-- Only the physical radii of active slots occur. Untouched slots
need not use the same radii as another thermal chart. -/
theorem scale_selected (r : Slots m n) (R : Radii n) (rad : Fin m→ℝ) (hRad : ∀j,rad j≠0)
    (hMatch : ∀i,rad (label r i)=relativeRadius R i) (a : Y) :
    selectArray r (scale rad hRad a)=forward R (selectArray r a) := by
  have he (b : Y) (i : Idx n) :
      VisitStackArrayRows.read i (selectArray r b)=readBlock (label r i) b := by
    change VisitStackArrayRows.read i ((splitCLM n (r.pack (0,b))).2)=_
    rw [split_second,read_pack]
    rfl
  apply VisitStackFlatRows.rows_ext
  intro i
  rw [he,read_forward,he,scaled_read,hMatch]

/-- The raw query on the left is the inverse of the exact originally
selected full-slot chart, not the inverse of a substituted whole tree.
Only the selected part of that inverse is used. -/
theorem inverse_selected (R : Radii n) (P : Program X n)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (Eₚ : X×A≃X×A)
    (hScaled : ∀z,(Eₚ z).1=z.1 ∧ (Eₚ z).2=observedArray (scaled R P) z)
    (a' : Y) (x : X) :
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := selectArray r (C.symm (x,a')).2
    Eₚ.symm (x,forward R (selectArray r a'))=(x,forward R α) := by
  intro C α
  let E₀ := native e
  let y := C.symm (x,a')
  have hSel : (y.1,α)=E₀.symm (x,selectArray r a') := by
    have h := select_full_inverse r hr E₀ (x,a')
    rw [←chart_eq_full r hr e] at h
    change selectPair r y=E₀.symm (selectPair r (x,a')) at h
    rw [select_pair r x a'] at h
    have hL : selectPair r y=(y.1,α) := select_pair r y.1 y.2
    exact hL.symm.trans h
  have hRaw : E₀ (y.1,α)=(x,selectArray r a') := by
    rw [hSel,Equiv.apply_symm_apply]
  change native e (y.1,α)=(x,selectArray r a') at hRaw
  rw [native_readout P e he] at hRaw
  have hx : y.1=x := congrArg Prod.fst hRaw
  have ho : observedArray P (x,α)=selectArray r a' := by
    have h := congrArg Prod.snd hRaw
    rwa [hx] at h
  apply Eₚ.injective
  rw [Equiv.apply_symm_apply]
  have ht : (Eₚ (x,forward R α)).2=forward R (selectArray r a') :=
    (hScaled _).2.trans ((observed_scale R P x α).trans (congrArg (forward R) ho))
  exact Prod.ext (hScaled (x,forward R α)).1.symm ht.symm

theorem frozen_schedule (R : Radii n) (P : Program X n)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (Eₚ : X×A≃X×A)
    (hScaled : ∀z,(Eₚ z).1=z.1 ∧ (Eₚ z).2=observedArray (scaled R P) z)
    (a' : Y) :
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := fun x : X=>selectArray r (C.symm (x,a')).2
    let b' := forward R (selectArray r a')
    (fun x : X=>nativeRead R P (x,α x)) =
      fun x : X=>readInputs (scaled R P) x (Eₚ.symm (x,b')).2 b' := by
  intro C α b'
  funext x
  have hi := inverse_selected R P r hr e he Eₚ hScaled a' x
  change Eₚ.symm (x,b')=(x,forward R (α x)) at hi
  have hObs := congrArg Prod.snd (congrArg Eₚ hi)
  rw [Equiv.apply_symm_apply,(hScaled (x,forward R (α x))).2,observed_scale] at hObs
  have heq : nativeRead R P (x,α x)=readInputs (scaled R P) x (forward R (α x))
      (forward R (observedArray P (x,α x))) :=
    (routed_exact (scaled R P) x (forward R (α x)) (forward R (observedArray P (x,α x)))).symm
  rw [hi]
  exact heq.trans (congrArg (readInputs (scaled R P) x (forward R (α x))) hObs.symm)

#print axioms scale_selected
#print axioms frozen_schedule
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedScheduledRead.scale_selected
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedScheduledRead.frozen_schedule
end
end ColdStartV13.V0808GainB2SelectedScheduledRead
