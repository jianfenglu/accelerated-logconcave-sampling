import ColdStartV13.VisitGaussianV0704Step103DecoderExecutableTable

namespace ColdStartV13.VisitGaussianV0704Step115DecoderMeasuredExecutable
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeCompareVisit (State reference)
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeReferenceIH (reference_exists)
open ColdStartV13.VisitGaussianV0704Step102DecoderExecutableValues (accumulate_measurable)
open ColdStartV13.VisitGaussianV0704Step103DecoderExecutableTable (ref)
open MeasureTheory WithLp
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "run" => VisitController.visit

private theorem cfg_of_ref {p : ℕ} {s s' : State p d} {a : Addr p}
    (he : reference s a=some s') : referCfg s.cfg a=some s'.cfg := by
  have h := congrArg (Option.map State.cfg) he
  cases e : referCfg s.cfg a with
  | none => simp [VisitGaussianOffTreeCompareVisit.reference,e] at h
  | some r => simpa [VisitGaussianOffTreeCompareVisit.reference,e] using h

private def Invariant (C : Data d) (g : Vec d→Vec d) (k : ℕ) : Prop :=
  ∀ {H : Type u} [MeasurableSpace H] {b : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (_ : Family C b k cfg s) (n : H→Noise C.p d)
    (_ : ∀ p r,Measurable (fun h=>toLp 2 (n h p r) : H→E)),
      Measurable (fun h=>toLp 2 (run C.q C.L g (n h) k (s h).cfg).value : H→E) ∧
      Measurable (fun h=>toLp 2 ((run C.q C.L g (n h) k (s h).cfg).output.getD 0) : H→E)

private theorem base (C : Data d) (g : Vec d→Vec d)
    (hg : Measurable (fun x : E=>(toLp 2 (g (ofLp x)) : E))) : Invariant.{u} C g 0 := by
  intro H _ b cfg s T n hn
  have ht (h:H) : (s h).cfg.task=cfg.task := congrArg Layout.task (T.layout h)
  by_cases hd : cfg.task=.decode
  · have e₁ : (fun h=>toLp 2 (run C.q C.L g (n h) 0 (s h).cfg).value : H→E)=(fun _=>0) :=
      funext fun h=>by simp [VisitController.visit,ht h,hd]
    have e₂ : (fun h=>toLp 2 ((run C.q C.L g (n h) 0 (s h).cfg).output.getD 0) : H→E)=
        (fun h=>toLp 2 (s h).cfg.row.center) := funext fun h=>by simp [VisitController.visit,ht h,hd]
    exact ⟨e₁.symm ▸ measurable_const,e₂.symm ▸ T.y⟩
  · have e₁ : (fun h=>toLp 2 (run C.q C.L g (n h) 0 (s h).cfg).value : H→E)=
        (fun h=>toLp 2 (g (s h).cfg.row.center)) := funext fun h=>by simp [VisitController.visit,ht h,hd]
    have e₂ : (fun h=>toLp 2 ((run C.q C.L g (n h) 0 (s h).cfg).output.getD 0) : H→E)=
        (fun _=>0) := funext fun h=>by simp [VisitController.visit,ht h,hd]
    exact ⟨e₁.symm ▸ (hg.comp T.y),e₂.symm ▸ measurable_const⟩

private theorem measured_ref (C : Data d) (g : Vec d→Vec d) (k : ℕ) (ih : Invariant.{u} C g k)
    {H : Type u} [MeasurableSpace H] {b : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b (k+1) cfg s) (n : H→Noise C.p d)
    (hn : ∀ p r,Measurable (fun h=>toLp 2 (n h p r) : H→E))
    (a : Addr C.p×ℝ) (ha : a∈activeRefs cfg.row) :
    Measurable (fun h=>toLp 2 (ref C g (n h) k (s h).cfg a.1).value : H→E) := by
  classical
  let q : State C.p d := ⟨cfg,fun _=>0⟩
  obtain ⟨q',hq⟩ := reference_exists q (shapes C T.ready.1).1 a ha
  have hEx (h:H) : ∃ r,reference (s h) a.1=some r := by
    exact reference_exists (s h) (shapes C (T.live h).1).1 a (by rwa [active (T.layout h)])
  choose s' hs' using hEx
  have hFamily := VisitGaussianOffTreeHistoryState.reference T a.1 (cfg_of_ref hq) hs'
  have hm := (ih (H:=H) (b:=b+1) (cfg:=q'.cfg) (s:=s') hFamily n hn).1
  have he : (fun h=>toLp 2 (ref C g (n h) k (s h).cfg a.1).value : H→E)=
      fun h=>toLp 2 (run C.q C.L g (n h) k (s' h).cfg).value := by
    funext h
    simp only [ref,cfg_of_ref (hs' h),Option.map_some,Option.getD_some]
  exact he.symm ▸ hm

private theorem step (C : Data d) (g : Vec d→Vec d) (k : ℕ) (ih : Invariant.{u} C g k) :
    Invariant.{u} C g (k+1) := by
  intro H _ b cfg s T n hn
  obtain ⟨S,G,hS,hG,hTable⟩:=VisitGaussianV0704Step103DecoderExecutableTable.actual T g n hn
    (measured_ref C g k ih T n hn)
  let f := fun (i : Clock C.p) h=>outputCfg (s h).cfg (gridRows C.q C.L (s h).cfg (fun j=>S h j) (fun j=>G h j)) i
  let child := fun (i : Clock C.p) h=>run C.q C.L g (n h) k (f i h)
  have hc (i : Clock C.p) := ih (H:=H) (b:=b+1) (cfg:=outputCfg cfg (gridRows C.q C.L cfg 0 0) i)
    (s:=fun h=>({cfg:=f i h,forces:=fun _=>0} : State C.p d))
    (VisitGaussianV0704Step102DecoderExecutableValues.output T S G hS hG i) n hn
  have ht (h:H) : (s h).cfg.task=cfg.task := congrArg Layout.task (T.layout h)
  have hd (h:H) : (s h).cfg.row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (T.layout h)
  have hp (h:H) : (s h).cfg.path=cfg.path := congrArg Layout.path (T.layout h)
  by_cases hDec : cfg.task=.decode
  · have e (h:H) : (run C.q C.L g (n h) (k+1) (s h).cfg).output=
        (child 0 h).output := by
      rw [VisitController.visit,ite_eq_left ((ht h).trans hDec)]
      change (run C.q C.L g (n h) k (outputCfg (s h).cfg
        (generatedTable C.q C.L g (n h) k (s h).cfg) 0)).output=_
      rw [hTable h]
    have e₀ (h:H) : (run C.q C.L g (n h) (k+1) (s h).cfg).value=(child 0 h).value := by
      rw [VisitController.visit,ite_eq_left ((ht h).trans hDec)]
      change (run C.q C.L g (n h) k (outputCfg (s h).cfg
        (generatedTable C.q C.L g (n h) k (s h).cfg) 0)).value=_
      rw [hTable h]
    refine ⟨?_,?_⟩
    · simpa only [e₀,child] using (hc 0).1
    · simpa only [e,child] using (hc 0).2
  · let l := List.finRange ((2^C.p)^2+1)
    let y := fun h=>accumulate (l.map fun i=>(outputWeight C.p i,child i h))
    let z := fun h=>toLp 2 (readGain (n h) (s h).cfg)
    have hz : Measurable z := by
      have H : z=(fun h=>toLp 2 (readGain (n h) cfg)) := by
        funext h
        simp only [z,readGain,ht h,hp h]
      rw [H]
      exact hn cfg.path _
    have hy : Measurable (fun h=>toLp 2 (y h) : H→E) :=
      accumulate_measurable l (outputWeight C.p) child (fun i _=>(hc i).1)
    have e (h:H) : (run C.q C.L g (n h) (k+1) (s h).cfg).output=none := by
      rw [VisitController.visit,ite_eq_right (fun e=>hDec ((ht h).symm.trans e))]
    have e₀ (h:H) : toLp 2 (run C.q C.L g (n h) (k+1) (s h).cfg).value =
        if cfg.task=.auxiliary then toLp 2 (y h)-cfg.row.speed⁻¹ • z h else toLp 2 (y h) := by
      rw [VisitController.visit,ite_eq_right (fun e=>hDec ((ht h).symm.trans e))]
      change toLp 2 (if (s h).cfg.task=.auxiliary then
        accumulate (l.map fun i=>(outputWeight C.p i,run C.q C.L g (n h) k
          (outputCfg (s h).cfg (generatedTable C.q C.L g (n h) k (s h).cfg) i))) -
          (s h).cfg.row.speed⁻¹ • readGain (n h) (s h).cfg else
        accumulate (l.map fun i=>(outputWeight C.p i,run C.q C.L g (n h) k
          (outputCfg (s h).cfg (generatedTable C.q C.L g (n h) k (s h).cfg) i))))=_
      rw [hTable h,ht h,hd h]
      split <;> rfl
    refine ⟨?_,?_⟩
    · rw [funext e₀]
      by_cases ha:cfg.task=.auxiliary
      · simp only [ite_eq_left ha]
        exact hy.sub (hz.const_smul (cfg.row.speed⁻¹))
      · simp only [ite_eq_right ha]
        exact hy
    · simpa only [e,Option.getD_none,WithLp.toLp_zero] using
        (measurable_const : Measurable (fun _ : H=>(0:E)))

/-- Exact joint Borel output of the original recursive executable at
fixed geometry, including all actual auxiliary references. This is
not a statement about the differentiable comparison surrogate. -/
theorem actual (C : Data d) (g : Vec d→Vec d)
    (hg : Measurable (fun x : E=>(toLp 2 (g (ofLp x)) : E))) (k : ℕ) : Invariant.{u} C g k :=
  Nat.rec (motive:=Invariant.{u} C g) (base C g hg) (step C g) k

end
end ColdStartV13.VisitGaussianV0704Step115DecoderMeasuredExecutable
#print axioms ColdStartV13.VisitGaussianV0704Step115DecoderMeasuredExecutable.actual
