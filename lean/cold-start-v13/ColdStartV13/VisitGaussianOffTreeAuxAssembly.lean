import ColdStartV13.VisitGaussianOffTreeAuxStep
import ColdStartV13.VisitGaussianOffTreeSubTape

namespace ColdStartV13.VisitGaussianOffTreeAuxAssembly
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeCompareNode ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

abbrev RT (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Ref cfg) := KR C k cfg j→E
abbrev OT (C : Data d) (k : ℕ) (cfg : Config C.p d) (j : Clock C.p) := KO C k cfg j→E
abbrev Tapes (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  ((((j:Ref cfg)→RT C k cfg j)×E)×E)×((j:Clock C.p)→OT C k cfg j)
abbrev RefReader (C : Data d) (k : ℕ) (cfg : Config C.p d) (H : Type*) :=
  (j:Ref cfg)→H×RT C k cfg j→E
abbrev OutReader (C : Data d) (k : ℕ) (cfg : Config C.p d) (H : Type*) :=
  (j:Clock C.p)→(H×Z)×OT C k cfg j→E

def readW {H : Type*} (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (F : RefReader C k cfg H) (y : H×Tapes C k cfg) : E :=
  VisitGaussianOffTreeReferenceLaw.shift (fun j : Ref cfg=>(rowAt cfg j).2)
    cfg.row.radius (VisitShift.endpoint (VisitScales.R C.q (cfg.row.radius*cfg.row.speed)))
    (ForceTree.noiseVariance (outputWeight C.p) k) (shiftNorm cfg.scope cfg.row)
    (fun j=>F j (y.1,y.2.1.1.1 j),y.2.1.1.2)

def rendered {H : Type*} (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (hv : Valid C cfg.row.radius (VisitScales.R C.q (cfg.row.radius*cfg.row.speed)) cfg.row.speed)
    (B : ClockBank d) (x : H→E) (F : RefReader C k cfg H) (O : OutReader C k cfg H)
    (y : H×Tapes C k cfg) : E :=
  let z := (readW C k cfg F y,y.2.1.2)
  run C hv (B cfg.row.radius (VisitScales.R C.q (cfg.row.radius*cfg.row.speed)) cfg.row.speed)
    (x y.1) z (fun i=>O i ((y.1,z),y.2.2 i)) - C.frame.force cfg.row.radius (x y.1)

private theorem var_nonneg (C : Data d) (k : ℕ) :
    0≤ForceTree.noiseVariance (outputWeight C.p) k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_nonneg zero_le_one (mul_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg (outputWeight C.p i)) ih)

set_option maxHeartbeats 420000 in
/-- The probabilistic assembly of the source-exact auxiliary step.
Given the pointwise replay identity (purely deterministic, using the
same source addresses), sole random inputs are the previously proved
single-child induction laws. No conditional independence is assumed:
the native tape split identifies and justifies the full product. -/
theorem actual {H : Type*} [MeasurableSpace H] (C : Data d) (B : ClockBank d)
    (bank : GenuineBank C B) (k : ℕ) {b : ℕ} {cfg : Config C.p d}
    (s : H→State C.p d) (S : Family C b (k+1) cfg s) (task : cfg.task=.auxiliary)
    (F : RefReader C k cfg H) (O : OutReader C k cfg H)
    (hF : ∀j,Measurable (F j)) (hO : ∀j,Measurable (O j))
    (hFLaw : ∀ h j,(Measure.pi (fun _ : KR C k cfg j=>γ)).map (fun a=>F j (h,a)) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/childSpeed cfg j))
    (hOLaw : ∀ h z i,(Measure.pi (fun _ : KO C k cfg i=>γ)).map (fun a=>O i ((h,z),a)-
          forceFit C (VisitGaussianOffTreeLive.valid C S.ready) (center (s h)) z (outIndex i)) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/cfg.row.speed))
    (hReplay : ∀ h z,centered C B (k+1) cfg (s h) z =
      rendered C k cfg (VisitGaussianOffTreeLive.valid C S.ready) B (fun h=>center (s h)) F O
        (h,splitTape C k cfg task z)) :
    let Γ := Measure.pi (fun _ : Slot C (k+1) cfg=>γ)
    Measurable (fun p : H×(Slot C (k+1) cfg→E)=>centered C B (k+1) cfg (s p.1) p.2) ∧
    ∀ h,Γ.map (centered C B (k+1) cfg (s h)) =
      normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) (k+1))/cfg.row.speed) := by
  intro Γ
  let hv := VisitGaussianOffTreeLive.valid C S.ready
  let x := fun h=>center (s h)
  let r := cfg.row.radius
  let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
  let δ := cfg.row.speed
  let Ψ := B r R δ
  obtain ⟨A,φ,HG⟩:=bank hv
  have hx : Measurable x := center_measurable S
  have hWM : Measurable (readW C k cfg F) := by unfold readW VisitGaussianOffTreeReferenceLaw.shift; fun_prop
  let z := fun y : H×Tapes C k cfg => (readW C k cfg F y,y.2.1.2)
  have hz : Measurable z := hWM.prodMk (by fun_prop)
  have hR : Measurable (rendered C k cfg hv B x F O) := by
    change Measurable (fun y : H×Tapes C k cfg =>
      run C hv Ψ (x y.1) (z y) (fun i=>O i ((y.1,z y),y.2.2 i)) -
        C.frame.force r (x y.1))
    have ha (j:Clock C.p) : Measurable (fun y : H×Tapes C k cfg=>O j ((y.1,z y),y.2.2 j)) :=
      (hO j).comp ((measurable_fst.prodMk hz).prodMk (by fun_prop))
    exact (VisitGaussianOffTreeCompareNode.measurable C hv A φ Ψ HG _ _ _ (hx.comp measurable_fst) hz ha).sub
      ((C.frame.force_lip (radius_pos C hv) hv.radius_hi).continuous.measurable.comp (hx.comp measurable_fst))
  have htape:=split_measurable C k cfg task
  refine ⟨?_,?_⟩
  · have he : (fun p : H×(Slot C (k+1) cfg→E)=>centered C B (k+1) cfg (s p.1) p.2) =
      rendered C k cfg hv B x F O ∘
        (fun p=> (p.1,splitTape C k cfg task p.2)) := funext (fun p=>hReplay p.1 p.2)
    rw [he]
    exact hR.comp (measurable_fst.prodMk (htape.comp measurable_snd))
  · intro h
    have he : centered C B (k+1) cfg (s h) =
        (fun a=>rendered C k cfg hv B x F O (h,a)) ∘ splitTape C k cfg task :=
      funext (hReplay h)
    have hSlice : Measurable (fun a : Tapes C k cfg => rendered C k cfg hv B x F O (h,a)) :=
      hR.comp (measurable_const.prodMk measurable_id)
    change (Measure.pi (fun _ : Slot C (k+1) cfg=>γ)).map (centered C B (k+1) cfg (s h)) = _
    rw [he,←Measure.map_map hSlice htape,split_law C 0 S.ready task]
    have hg := VisitGaussianOffTreeLive.shapes C S.ready.1
    have hD := VisitGaussianOffTreeReferenceMass.actual cfg hg.1
    have hRad := VisitGaussianOffTreeLive.radicand C S.ready
    have hstep := VisitGaussianOffTreeAuxStep.step C hv A φ Ψ HG (x h) k
      (fun j=>Measure.pi (fun _ : KR C k cfg j=>γ))
      (fun j=>Measure.pi (fun _ : KO C k cfg j=>γ))
      (fun j=>(rowAt cfg j).2) (childSpeed cfg) (shiftNorm cfg.scope cfg.row)
      hD hRad (var_nonneg C k) (fun j a=>F j (h,a))
      (fun j=>(hF j).comp measurable_prodMk_left) (hFLaw h)
      (fun j p=>O j ((h,p.1),p.2))
      (fun j=>(hO j).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) (hOLaw h)
    exact hstep
end
end ColdStartV13.VisitGaussianOffTreeAuxAssembly
#print axioms ColdStartV13.VisitGaussianOffTreeAuxAssembly.actual
