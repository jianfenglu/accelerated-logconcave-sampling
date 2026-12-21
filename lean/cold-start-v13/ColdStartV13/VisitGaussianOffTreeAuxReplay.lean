import ColdStartV13.VisitGaussianOffTreeAuxAssembly
import ColdStartV13.VisitGaussianOffTreeAuxRenderer
import ColdStartV13.VisitGaussianOffTreeReferenceIH
import ColdStartV13.VisitGaussianOffTreeOutputIH

open private ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport from ColdStartV13.VisitGaussianOffTreeOutputIH
namespace ColdStartV13.VisitGaussianOffTreeAuxReplay
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeCompareSupport ColdStartV13.VisitGaussianOffTreeFiniteReplay
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianOffTreeAuxRequests ColdStartV13.VisitGaussianOffTreeTapePull
open ColdStartV13.VisitGaussianOffTreeSubTape ColdStartV13.VisitGaussianOffTreeAuxAssembly
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeVarianceBlock
open MeasureTheory ProbabilityTheory WithLp Finset
noncomputable section
universe u
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

attribute [local irreducible] VisitGaussianOffTreeSolve.forceFit VisitGaussianOffTreeSolve.fit

private theorem get_sum {X : Type*} (xs : List X) (f : X→E) :
    (∑ j : Fin xs.length,f (xs.get j))=(xs.map f).sum := by
  simp only [Fin.sum_univ_def,List.get_eq_getElem]
  rw [←List.ofFn_eq_map,List.ofFn_getElem_eq_map xs f]

private theorem run_transport (C : Data d) (B : ClockBank d)
    {r R δ r' R' δ' : ℝ} (h : Valid C r R δ) (h' : Valid C r' R' δ')
    (hr : r=r') (hR : R=R') (hd : δ=δ') (x : E) (z : Z) (f : Clock C.p→E) :
    VisitGaussianOffTreeCompareNode.run C h (B r R δ) x z f =
      VisitGaussianOffTreeCompareNode.run C h' (B r' R' δ') x z f := by
  subst r'
  subst R'
  subst δ'
  rfl

set_option maxHeartbeats 430000 in
/-- Replay the actual auxiliary successor on one native finite packet,
using only original reference occurrences and actual numerical output
rows. Measure-theoretic identities are not needed for this replay. -/
theorem actual {H : Type u} [MeasurableSpace H] (C : Data d) (B : ClockBank d) (k : ℕ)
    {b : ℕ} {cfg : Config C.p d} (s : H→State C.p d)
    (S : Family C b (k+1) cfg s) (task : cfg.task=.auxiliary)
    (RC : Ref cfg→Config C.p d) (RF : Ref cfg→H→State C.p d)
    (hrCfg : ∀ j, referCfg cfg (rowAt cfg j).1=some (RC j))
    (hrState : ∀ j h,VisitGaussianOffTreeCompareVisit.reference (s h) (rowAt cfg j).1=some (RF j h))
    (hrFamily : ∀j,Family C (b+1) k (RC j) (RF j))
    (hrTask : ∀ j,(RC j).task=.auxiliary)
    (hrStored : ∀ j h,(s h).forces (rowAt cfg j).1 =
      C.frame.force (RF j h).cfg.row.radius (center (RF j h))) :
    let nominal := fun i : Clock C.p=>outputCfg cfg (gridRows C.q C.L cfg 0 0) i
    let hv := VisitGaussianOffTreeLive.valid C S.ready
    let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
    let ω := VisitShift.endpoint R
    let x := fun h=>center (s h)
    let sx := fun p : H×Z=>readCorrection (s p.1)+(cfg.row.radius*ω) • p.2.1
    let Q := fun p : H×Z=>forceFit C hv (x p.1) p.2
    let U := fun p : H×Z=>gridRows C.q C.L (s p.1).cfg (fun j=>sx p j) (fun j=>p.2.2 j)
    let child := fun (i : Clock C.p) p=>VisitGaussianOffTreeCompareVisit.output (s p.1) (U p) (Q p) i
    let F : RefReader C k cfg H := fun j p =>
      centered C B k (RC j) (RF j p.1) (refRead C k cfg (RC j) j (hrCfg j) p.2)
    let O : OutReader C k cfg H := fun j p =>
      centered C B k (nominal j) (child j p.1) p.2 + Q p.1 (outIndex j)
    (∀i,Family C (b+1) k (nominal i) (child i)) →
    (∀ i p,C.frame.force (child i p).cfg.row.radius (center (child i p)) = Q p (outIndex i)) →
    ∀ h a,centered C B (k+1) cfg (s h) a =
      rendered C k cfg hv B x F O (h,splitTape C k cfg task a) := by
  intro nominal hv R ω x sx Q U child F O hoFamily hoForce h a
  let st := s h
  let n := inflate C (k+1) cfg (fun _=>0) a
  let packed := splitTape C k cfg task a
  have ha : project C (k+1) cfg n=a :=
    project_inflate C (k+1) cfg (requests_nodup C S.ready (fun _=>0) (fun _ _=>0)) _ a
  have hn := current_project C k cfg task n
  rw [ha] at hn
  let rr := fun addr=>((reference st addr).map (VisitGaussianOffTreeCompareVisit.visit C B n k)).getD ⟨0,none,[]⟩
  have hRef (j:Ref cfg) :
      F j (h,packed.1.1.1 j)=(rr (rowAt cfg j).1).ret-(st.forces (rowAt cfg j).1) := by
    have he := ref_project C k cfg (RC j) j (hrCfg j) task n
    rw [ha] at he
    change centered C B k (RC j) (RF j h) (refRead C k cfg (RC j) j (hrCfg j) (packed.1.1.1 j))=_
    rw [he,VisitGaussianOffTreeAuxCache.actual C B n k (RC j) (RF j h) ((hrFamily j).layout h)
      ((congrArg Layout.task ((hrFamily j).layout h)).trans (hrTask j))]
    rw [←hrStored j h]
    simp only [rr,st,hrState j h,Option.map_some,Option.getD_some]
  have hr : st.cfg.row.radius=cfg.row.radius := congrArg (Label.r ∘ Layout.row) (S.layout h)
  have hd : st.cfg.row.speed=cfg.row.speed := congrArg (Label.δ ∘ Layout.row) (S.layout h)
  have hR : radiusRatio C st=R := by simp only [radiusRatio,R,hr,hd]
  have hD : shiftNorm st.cfg.scope st.cfg.row=shiftNorm cfg.scope cfg.row :=
    VisitGaussianOffTreeCreatorError.shiftNorm_eq (S.layout h)
  have hRefs := VisitGaussianOffTreeLayout.active (S.layout h)
  let N : E := toLp 2 (n st.cfg.path .shift)
  let G : E := toLp 2 (n st.cfg.path .auxiliary)
  have hp : st.cfg.path=cfg.path := congrArg Layout.path (S.layout h)
  have hN : packed.1.1.2=N := by simpa only [packed,N,hp] using hn.1
  have hG : packed.1.2=G := by simpa only [packed,G,hp] using hn.2
  let shift := rawShift C st k (((activeRefs st.cfg.row).map (fun j=>j.2 • (rr j.1).ret)).sum) N
  let W := normalizedW C st shift
  let z := (W,G)
  have hW : readW C k cfg F (h,packed)=W := by
    unfold readW W shift
    rw [VisitGaussianOffTreeAuxRenderer.normalized_eq C st k (fun j=>(rr j).ret) N]
    simp only [VisitGaussianOffTreeReferenceLaw.shift,hr,hR,hD,hN]
    simp_rw [hRef]
    let f : Addr C.p × ℝ → E := fun j=>j.2 • ((rr j.1).ret-st.forces j.1)
    have h₀ : (∑ j : Ref cfg, f (rowAt cfg j)) = ((activeRefs cfg.row).map f).sum :=
      get_sum (activeRefs cfg.row) f
    have h₁ : (∑ j : Ref st.cfg, f (rowAt st.cfg j)) = ((activeRefs st.cfg.row).map f).sum :=
      get_sum (activeRefs st.cfg.row) f
    have hSum : (∑ j : Ref cfg, f (rowAt cfg j)) = ∑ j : Ref st.cfg, f (rowAt st.cfg j) :=
      h₀.trans ((congrArg (fun l : List (Addr C.p × ℝ)=> (l.map f).sum) hRefs.symm).trans h₁.symm)
    rw [hSum]
  have hrw : 0<cfg.row.radius*ω := by
    apply mul_pos (radius_pos C hv)
    unfold ω VisitShift.endpoint
    apply Real.sqrt_pos.2
    nlinarith [pow_le_pow_left₀ (ratio_pos C hv).le hv.ratio_hi 2]
  have hOutShift : sx (h,z)=shift := by
    change readCorrection st + (cfg.row.radius*ω) •
      ((st.cfg.row.radius*VisitShift.endpoint (radiusRatio C st))⁻¹ •
        (shift-readCorrection st)) = shift
    simp only [hr,hR,smul_smul]
    change readCorrection st+((cfg.row.radius*ω)*(cfg.row.radius*ω)⁻¹) •
      (shift-readCorrection st)=shift
    rw [mul_inv_cancel₀ hrw.ne',one_smul]
    abel
  have hQEq :
      forceFit C (VisitGaussianOffTreeLive.valid C (S.live h)) (center st) z=Q (h,z) :=
    ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport C _ hv hr hR hd _ _
  have outVal (i : Clock C.p) :
      O i ((h,z),packed.2 i) =
        (VisitGaussianOffTreeCompareVisit.visit C B n k (output st (gridRows C.q C.L st.cfg (fun j=>shift j) (fun j=>G j))
          (Q (h,z)) i)).ret := by
    have he := out_project C k cfg i task n
    rw [ha] at he
    change centered C B k (nominal i) (child i (h,z)) (packed.2 i)+Q (h,z) (outIndex i)=_
    rw [he,VisitGaussianOffTreeAuxCache.actual C B n k (nominal i) (child i (h,z))
      ((hoFamily i).layout (h,z))
      ((congrArg Layout.task ((hoFamily i).layout (h,z))).trans task),hoForce i (h,z)]
    simp only [sub_add_cancel,child,U,hOutShift,z,st]
  have hStTask : st.cfg.task=.auxiliary := (congrArg Layout.task (S.layout h)).trans task
  have hNativeW : W =
      VisitGaussianOffTreeReferenceLaw.shift (fun j : Ref st.cfg=>(rowAt st.cfg j).2) st.cfg.row.radius
        (VisitShift.endpoint (radiusRatio C st)) (ForceTree.noiseVariance (outputWeight C.p) k)
        (shiftNorm st.cfg.scope st.cfg.row) (fun j=>(rr (rowAt st.cfg j).1).ret-st.forces (rowAt st.cfg j).1,N) :=
    VisitGaussianOffTreeAuxRenderer.normalized_eq C st k (fun j=>(rr j).ret) N
  have hAux : (VisitGaussianOffTreeCompareVisit.visit C B n (k+1) st).ret-
      C.frame.force st.cfg.row.radius (center st) =
      VisitGaussianOffTreeCompareNode.run C (VisitGaussianOffTreeLive.valid C (S.live h))
        (B st.cfg.row.radius (radiusRatio C st) st.cfg.row.speed) (center st) z
        (fun i=>(VisitGaussianOffTreeCompareVisit.visit C B n k (output st
          (gridRows C.q C.L st.cfg (fun j=>shift j) (fun j=>G j))
          (forceFit C (VisitGaussianOffTreeLive.valid C (S.live h)) (center st) z) i)).ret)-
      C.frame.force st.cfg.row.radius (center st) := by
    dsimp only [z]
    rw [hNativeW]
    exact VisitGaussianOffTreeAuxRenderer.aux_succ C B n st (S.live h) hStTask
  have hRendered : rendered C k cfg hv B x F O (h,packed) =
      VisitGaussianOffTreeCompareNode.run C hv (B cfg.row.radius R cfg.row.speed) (x h) z
        (fun i=>O i ((h,z),packed.2 i)) - C.frame.force cfg.row.radius (x h) := by
    change VisitGaussianOffTreeCompareNode.run C hv (B cfg.row.radius R cfg.row.speed) (x h)
        (readW C k cfg F (h,packed),packed.1.2)
        (fun i=>O i ((h,(readW C k cfg F (h,packed),packed.1.2)),packed.2 i)) -
          C.frame.force cfg.row.radius (x h) = _
    rw [hW,hG]
  change (VisitGaussianOffTreeCompareVisit.visit C B n (k+1) st).ret-
    C.frame.force st.cfg.row.radius (center st) = rendered C k cfg hv B x F O (h,packed)
  rw [hAux,hRendered]
  have hout : (fun i=>O i ((h,z),packed.2 i)) =
      fun i=>(VisitGaussianOffTreeCompareVisit.visit C B n k (output st
        (gridRows C.q C.L st.cfg (fun j=>shift j) (fun j=>G j)) (Q (h,z)) i)).ret := funext outVal
  rw [hout]
  simp only [hQEq]
  let f : Clock C.p→E := fun i=>
    (VisitGaussianOffTreeCompareVisit.visit C B n k (output st
      (gridRows C.q C.L st.cfg (fun j=>shift j) (fun j=>G j)) (Q (h,z)) i)).ret
  have hRun :
      VisitGaussianOffTreeCompareNode.run C (VisitGaussianOffTreeLive.valid C (S.live h))
        (B st.cfg.row.radius (radiusRatio C st) st.cfg.row.speed) (center st) z f =
      VisitGaussianOffTreeCompareNode.run C hv (B cfg.row.radius R cfg.row.speed) (x h) z f :=
    run_transport C B (VisitGaussianOffTreeLive.valid C (S.live h)) hv hr hR hd (center st) z f
  exact congrArg₂ (fun u v : E=>u-v) hRun (congrArg (fun u : ℝ=>C.frame.force u (center st)) hr)
end
end ColdStartV13.VisitGaussianOffTreeAuxReplay
#print axioms ColdStartV13.VisitGaussianOffTreeAuxReplay.actual
