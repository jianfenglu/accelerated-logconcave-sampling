import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitGaussianOffTreeLive
import ColdStartV13.VisitGaussianOffTreeCreatorError

namespace ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCreatorError
open ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeSolve (Valid radius_pos ratio_pos)
open MeasureTheory WithLp Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def loadCenter {p : ℕ} (cfg : Config p d) (a : Addr p) : E :=
  (cfg.scope.getRow a).elim 0 (fun r=>toLp 2 r.center)

/-- The state invariant at an actual fixed native layout. All varying
data are precisely the formal center, the stored formal centers and
already solved forces. Geometry, references, roles and scopes of
labels are fixed, and readiness is propagated by original builders. -/
structure Family {H : Type*} [MeasurableSpace H] (C : Data d)
    (b k : ℕ) (cfg : Config C.p d) (s : H→State C.p d) : Prop where
  ready : Ready C b k cfg
  live : ∀ h,Ready C b k (s h).cfg
  layout : ∀h,VisitGaussianOffTreeLayout.layout (s h).cfg=VisitGaussianOffTreeLayout.layout cfg
  y : Measurable (fun h=>toLp 2 (s h).cfg.row.center : H→E)
  loaded : ∀ a,Measurable (fun h=>loadCenter (s h).cfg a)
  force : ∀ a,Measurable (fun h=>(s h).forces a)

theorem correction_measurable {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (S : Family C b k cfg s) :
    Measurable (fun h=>readCorrection (s h)) := by
  let ref := cfg.row.refs
  have hR (h : H) : (s h).cfg.row.refs=ref :=
    congrArg (Label.refs ∘ Layout.row) (S.layout h)
  have hEq : (fun h=>readCorrection (s h)) =
      fun h=>(ref.map (fun a=>a.2 • (s h).forces a.1)).sum := by
    funext h
    simp only [readCorrection,hR]
  rw [hEq]
  induction ref with
  | nil => exact measurable_const
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact ((S.force a.1).const_smul a.2).add ih

theorem center_measurable {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (S : Family C b k cfg s) :
    Measurable (fun h=>center (s h)) :=
  S.y.add (correction_measurable S)

/-- The actual reference branch inherits the old force table and reads
one already stored formal center. The measured state does not add the
reference subtree's future randomness into its entry. -/
theorem reference {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg cfg' : Config C.p d} {s s' : H→State C.p d}
    (S : Family C b (k+1) cfg s) (a : Addr C.p)
    (ha : referCfg cfg a=some cfg')
    (hs : ∀ h,VisitGaussianOffTreeCompareVisit.reference (s h) a=some (s' h)) :
    Family C (b+1) k cfg' s' := by
  have hk (h:H) : referCfg (s h).cfg a=some (s' h).cfg := by
    have h' := congrArg (Option.map State.cfg) (hs h)
    cases he : referCfg (s h).cfg a with
    | none => simp [VisitGaussianOffTreeCompareVisit.reference,he] at h'
    | some c => simpa [VisitGaussianOffTreeCompareVisit.reference,he] using h'
  have eqscope (h:H) : (s' h).cfg.scope=(s h).cfg.scope ∧
      (s' h).forces=(s h).forces ∧
      toLp 2 (s' h).cfg.row.center=loadCenter (s h).cfg a := by
    unfold VisitGaussianOffTreeCompareVisit.reference referCfg at hs
    cases he : (s h).cfg.scope.getRow a with
    | none =>
      have hv:=hs h
      simp [he] at hv
    | some r =>
      have hS : ({s h with cfg:={ (s h).cfg with row:=r,path:=.reference a::(s h).cfg.path,task:=.auxiliary }} :
          State C.p d)=s' h := by
        simpa only [he,Option.map_some,Option.some.injEq] using hs h
      rw [←hS]
      simp [loadCenter,he]
  refine ⟨VisitGaussianOffTreeLive.reference C S.ready a ha,
    fun h=>VisitGaussianOffTreeLive.reference C (S.live h) a (hk h),?_,?_,?_,?_⟩
  · intro h
    have he := VisitGaussianOffTreeLayout.reference (S.layout h) a
    simpa only [hk h,ha,Option.map_some,Option.some.injEq] using he
  · simpa only [show (fun h=>toLp 2 (s' h).cfg.row.center : H→E) =
        (fun h=>loadCenter (s h).cfg a) from funext (fun h=>(eqscope h).2.2)] using S.loaded a
  · intro a'
    have he : (fun h=>loadCenter (s' h).cfg a')=(fun h=>loadCenter (s h).cfg a') := by
      funext h
      simp only [loadCenter,(eqscope h).1]
    rw [he]
    exact S.loaded a'
  · intro a'
    have he : (fun h=>(s' h).forces a')=(fun h=>(s h).forces a') :=
      funext (fun h=>congrFun (eqscope h).2.1 a')
    rw [he]
    exact S.force a'

/-- The end-clock on the traversal is a chosen actual physical family
at each valid deterministic geometry. It cannot choose a new exact
orbit depending on the realized entering data. -/
def GenuineBank (C : Data d) (B : ClockBank d) : Prop :=
  ∀ {r R δ : ℝ}, Valid C r R δ→
      ∃ A φ,VisitGaussianOffTreeOrbit.Genuine C r R δ A φ (B r R δ)

theorem exists_clock_bank (C : Data d) :
    ∃ B : ClockBank d,GenuineBank C B := by
  classical
  have h (r R δ : ℝ) : ∀ h : Valid C r R δ,
      ∃ Ψ A φ,VisitGaussianOffTreeOrbit.Genuine C r R δ A φ Ψ := by
    intro hv
    obtain ⟨A,φ,Ψ,hG,_⟩:=VisitGaussianOffTreeOrbit.actual C (radius_pos C hv)
      hv.radius_hi (ratio_pos C hv) hv.ratio_hi (δ:=δ)
    exact ⟨Ψ,A,φ,hG⟩
  let chooseBank : ClockBank d := fun r R δ=>
    if ok : Valid C r R δ then Classical.choose (h r R δ ok) else fun _ _ z=>z
  refine ⟨chooseBank,?_⟩
  intro r R δ ok
  dsimp only [chooseBank]
  simpa only [dite_eq_left ok] using Classical.choose_spec (h r R δ ok)
end
end ColdStartV13.VisitGaussianOffTreeHistoryState
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryState.reference
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryState.exists_clock_bank
