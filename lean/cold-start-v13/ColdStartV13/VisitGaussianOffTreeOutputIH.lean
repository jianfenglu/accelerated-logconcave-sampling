import ColdStartV13.VisitGaussianOffTreeFiniteReplay
import ColdStartV13.VisitGaussianOffTreeHistoryOutput
import ColdStartV13.VisitGaussianOffTreeVarianceBlock

namespace ColdStartV13.VisitGaussianOffTreeOutputIH
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

attribute [local irreducible] VisitGaussianOffTreeSolve.forceFit VisitGaussianOffTreeSolve.fit

private theorem force_transport (C : Data d) {r R δ r' R' δ' : ℝ}
    (h : Valid C r R δ) (h' : Valid C r' R' δ')
    (hr : r=r') (hR : R=R') (hδ : δ=δ') (x : E) (z : Z) :
    forceFit C h x z=forceFit C h' x z := by
  subst r'
  subst R'
  subst δ'
  rfl

private theorem center_transport (C : Data d) {r R δ r' R' δ' : ℝ}
    (h : Valid C r R δ) (h' : Valid C r' R' δ')
    (hr : r=r') (hR : R=R') (hδ : δ=δ') (x : E) (z : Z) :
    fit C h x z=fit C h' x z := by
  subst r'
  subst R'
  subst δ'
  rfl

set_option maxHeartbeats 420000 in
/-- After the clock reveals the literal physical pair, each output
entry is a deterministic update of that same enlarged history. Apply
the previous depth theorem separately at every fixed such history,
centered by the numerical force at the original output label. Joint
independence is not postulated here. -/
theorem actual {H : Type u} [MeasurableSpace H] (C : Data d)
    (B : ClockBank d) (k : ℕ) (ih : Invariant.{u} C B k)
    {b : ℕ} {cfg : Config C.p d} (s : H→State C.p d)
    (T : Family C b (k+1) cfg s) (hCons : ∀ h,Consistent C (s h))
    (ht : cfg.task=.auxiliary) (i : Clock C.p) :
    let nominal := outputCfg cfg (gridRows C.q C.L cfg 0 0) i
    let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
    let hv := VisitGaussianOffTreeLive.valid C T.ready
    let ω := VisitShift.endpoint R
    let sx := fun p : H×Z=>readCorrection (s p.1)+(cfg.row.radius*ω) • p.2.1
    let Q := fun p : H×Z=>forceFit C hv (center (s p.1)) p.2
    let U := fun p : H×Z=>gridRows C.q C.L (s p.1).cfg
      (fun j=>sx p j) (fun j=>p.2.2 j)
    let child := fun p=>VisitGaussianOffTreeCompareVisit.output (s p.1) (U p) (Q p) i
    Family C (b+1) k nominal child ∧
      (∀ p,(C.frame.force (child p).cfg.row.radius (center (child p)))=Q p (outIndex i)) ∧
      Measurable (fun p : (H×Z)×(Slot C k nominal→E)=>centered C B k nominal (child p.1) p.2) ∧
      ∀ p,(Measure.pi (fun _:Slot C k nominal=>γ)).map (centered C B k nominal (child p)) =
        normal (Real.sqrt (ForceTree.noiseVariance (outputWeight C.p) k)/cfg.row.speed) := by
  intro nominal R hv ω sx Q U child
  have T₀ : Family C b (k+1) cfg (fun p : H×Z=>s p.1) :=
    ⟨T.ready,fun p=>T.live p.1,fun p=>T.layout p.1,T.y.comp measurable_fst,
      fun a=>(T.loaded a).comp measurable_fst,fun a=>(T.force a).comp measurable_fst⟩
  have hsx : Measurable sx :=
    ((correction_measurable T).comp measurable_fst).add
      ((measurable_fst.comp measurable_snd).const_smul (cfg.row.radius*ω))
  have hω : 0<ω := by
    unfold ω VisitShift.endpoint
    apply Real.sqrt_pos.2
    nlinarith [pow_le_pow_left₀ (ratio_pos C hv).le hv.ratio_hi 2]
  have hn : cfg.row.radius*ω≠0 := (mul_pos (radius_pos C hv) hω).ne'
  have hr (p:H×Z) : (s p.1).cfg.row.radius=cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) (T.layout p.1)
  have hd (p:H×Z) : (s p.1).cfg.row.speed=cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) (T.layout p.1)
  have hR (p:H×Z) : radiusRatio C (s p.1)=R := by simp only [radiusRatio,R,hr,hd]
  have hw (p:H×Z) : normalizedW C (s p.1) (sx p)=p.2.1 := by
    simp only [normalizedW,sx,hr,hR,add_sub_cancel_left,smul_smul]
    change ((cfg.row.radius*ω)⁻¹*(cfg.row.radius*ω)) • p.2.1=p.2.1
    rw [inv_mul_cancel₀ hn,one_smul]
  have hMeas := VisitGaussianOffTreeHistoryOutput.output T₀ sx
      (fun p : H×Z=>p.2.2) hsx (measurable_snd.comp measurable_snd) i
  have hFamily : Family C (b+1) k nominal child := by
    let recovered := fun p : H×Z => VisitGaussianOffTreeCompareVisit.output (s p.1) (U p)
      (forceFit C hv (center (s p.1)) (normalizedW C (s p.1) (sx p),p.2.2)) i
    have he : recovered=child := by
      funext p
      unfold recovered
      rw [hw p]
    change Family C (b+1) k nominal recovered at hMeas
    rwa [he] at hMeas
  have hQ (p:H×Z) :
      forceFit C (VisitGaussianOffTreeLive.valid C (T.live p.1)) (center (s p.1)) p.2=Q p :=
    force_transport C _ hv (hr p) (hR p) (hd p) _ _
  have childCons (p:H×Z) : Consistent C (child p) := by
    have he := VisitGaussianOffTreeStoredForces.output C (s p.1)
      (VisitGaussianOffTreeLive.shapes C (T.live p.1).1).1 (hCons p.1)
      (VisitGaussianOffTreeLive.valid C (T.live p.1)) (sx p) p.2.2 i
    change Consistent C (VisitGaussianOffTreeCompareVisit.output (s p.1) (U p)
      (forceFit C (VisitGaussianOffTreeLive.valid C (T.live p.1)) (center (s p.1))
        (normalizedW C (s p.1) (sx p),p.2.2)) i) at he
    rw [hw p,hQ p] at he
    exact he
  have centerEq (p:H×Z) :
      center (child p)=fit C hv (center (s p.1)) p.2 (outIndex i) := by
    have he := output_eq C (s p.1) (VisitGaussianOffTreeLive.shapes C (T.live p.1).1).1
      (VisitGaussianOffTreeLive.valid C (T.live p.1)) (sx p) p.2.2 i
    dsimp only at he
    rw [hw p] at he
    change center (VisitGaussianOffTreeCompareVisit.output (s p.1) (U p)
      (forceFit C (VisitGaussianOffTreeLive.valid C (T.live p.1)) (center (s p.1)) p.2) i)=
        fit C (VisitGaussianOffTreeLive.valid C (T.live p.1)) (center (s p.1)) p.2 (outIndex i) at he
    rw [hQ p] at he
    exact he.trans (congrFun (center_transport C _ hv (hr p) (hR p) (hd p) _ _) (outIndex i))
  have hForce (p:H×Z) :
      C.frame.force (child p).cfg.row.radius (center (child p))=Q p (outIndex i) := by
    rw [centerEq p]
    change C.frame.force ((U p (outIndex i)).radius) _=_
    simp only [U,gridRows,hr,hd,Q,forceFit,nodeForce]
  have hi := ih (H:=H×Z) (b:=b+1) (cfg:=nominal) child hFamily childCons
    (show nominal.task=.auxiliary from ht)
  exact ⟨hFamily,hForce,hi.1,fun p=>hi.2 p⟩
end
end ColdStartV13.VisitGaussianOffTreeOutputIH
#print axioms ColdStartV13.VisitGaussianOffTreeOutputIH.actual
