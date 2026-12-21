import ColdStartV13.V0903TimeProjectedSign
import ColdStartV13.V0903TimeOriginalSign
import ColdStartV13.V0903TimeNativeSplit

namespace ColdStartV13.V0903TimeDataSign
open Real Filter InnerProductSpace MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitTerminalPaddedFrame (act ncol ldir init)
open VisitTerminalRankLift (gain)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalFullArrayPack (native)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitSubarrayCoordinates (spareCompletion)
open ScheduledComparisonLaw (phaseLaw)
open GibbsCurvature (scaledPotential gibbs)
open HeatEquation (density)
open HeatTail (heatLaw)
open VisitChartContinuity (obs)
open VisitChartDivergence (push)
open VisitAmbientGainPDE (raw full)
open VisitComplementDensity (pairDensity)
open V0903TimeOriginalFamily (fill)
open V0903TimePhysicalKL (normalized integrand fullRead kept moved)
open V0903TimeTwoNoise (shear)
open RelativeDeBruijn (densityLaw logRatio)
open V0903ClockRemainderPacking (pad)
open V0903ClockRemainderSpare (yrow nrow orow)
open V0903TimeScoreCoordinates (mark)
open V0903TimeProjectedSign (yinj ninj oinj)
open scoped Topology MeasureTheory
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

set_option maxHeartbeats 3300000 in
/-- The sign identity on original Data. In particular, neither term is
given as a derivative hypothesis. There is one whole-tree chart, and the
old likelihood is selected once for all s and all finite p. Both observed
scores are the normalized physical Haar densities; the current uses the
same old physical Jacobian R¹ and simultaneous transverse bank E¹ paid
by the finite-spare conditional price. -/
theorem actual (D:Data d) :
    let h:=D.H-1
    let m:=physicalCount D.p h+Wn D.p h
    let i:Fin m:=⟨0,by
      change 0<physicalCount D.p h+Wn D.p h
      have:0<physicalCount D.p h:=Nat.zero_lt_succ _;omega⟩
    let ξ:=Precision.ξ D.A D.k D.κ
    let prior₀:=gibbs (scaledPotential D.U D.a)
    let γ:=stdGaussian X
    let τ:=sqrt (1-(1/2:ℝ)^2)
    let Q:=((heatLaw prior₀ (τ^2)).prod γ).prod γ
    let Q':=(heatLaw prior₀ 1).prod γ
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior₀ (τ^2)))
    let q:=pairDensity (E:=X) (density prior₀ 1)
    ∃E₀:VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,
    let C:=native E₀
    (∀g₁ g₂ x,let z:=VisitTerminalRealizeInput.draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
      (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (C x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek (slot none) (C x) ∧
      ∀w:VisitTerminalAllNodeTape.N D.p h,
        (VisitNativeTraceRead.peek (slot (some (.inl w))) (C x),VisitNativeTraceRead.peek (slot (some (.inr w))) (C x))=
        VisitLocalActualRayEnvelope.actualLocalReadout D.frame g₁ g₂ w.val VisitTerminalAllVisitChart.zeroGain z) ∧
    (ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀y,VisitNativeTraceRead.peek (Fin.last m) (C y)=VisitNativeTraceRead.peek (Fin.last _) y) ∧
      ∀y w,C (y+VisitNativeTraceRead.atom (Fin.last m) w)=C y+VisitNativeTraceRead.atom (Fin.last _) w) ∧
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p (h+1)),
      let P:=phaseLaw D.frame h ξ hist (step+1)
      let η:=physicalCoeffs ζ
      let c:=fun t=>spareCompletion (η t)
      let μ:=fun t=>(fill P (c t)).map C
      ∃k:VisitJointPhaseWhite.Joint X→ℝ,ContDiff ℝ 2 k ∧ (∀x,0<k x) ∧
      let f:=fun t=>obs C (raw k (c t))
      (∀s∈Set.Icc (1/32:ℝ) (1/16),μ s=densityLaw (vol d (m+1)) (f s) ∧
        VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
        (∀x,DifferentiableAt ℝ (fun t=>f t x) s) ∧
        ∃U>0,∃r>0,∀ᶠt in 𝓝 s,μ t=densityLaw (vol d (m+1)) (f t) ∧ Measurable (f t) ∧
          ∀x,0≤f t x ∧ f t x≤U*exp (-r*‖x‖^2)) ∧
      ∀s∈Set.Ico (1/32:ℝ) (1/16),∀p:ℝ,10≤p →
      let F:=normalized volume V0903TimePhysicalDrop.keep.symm (integrand f η i (gain p) 1 0) s
      let F':=normalized (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
        (integrand f η i (gain p) (1/2) (fst ℝ X (ArraySpace (m+1) d))) s
      let T:=fullRead (d:=d) (η s) i (gain p)
      let A:((X×X)×X)→L[ℝ](X×X):=(shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
      let J:=fun t=>(klDiv (moved μ η i (gain p) t) Q).toReal
      let J':=fun t=>(klDiv (kept μ η i (gain p) t) Q').toReal
      let V:=push C (full k (c s) (deriv c s))
      let e:=fun t=>act (η t)
      let n:=fun t=>ncol (η t) i
      let z:=momentum (f s) (ldir (η s))
      let R:=fun x=>pad ((V x).2-VisitArrayConditioning.lift (deriv c s) (z x))
      let E:=fun x=>V0903ClockBodyTensor.pack (fun j=>momentum (f s) (init j) x-inner ℝ (init j) (e s) • z x)
      let Z:=((μ s).prod γ).prod γ
      let u₀:=mark (logRatio F g) yinj
      let uₙ:=mark (logRatio F g) ninj
      let w₀:=mark (logRatio F g) oinj
      let uₓ:=mark (logRatio F' q) (inl ℝ X X)
      let wₓ:=mark (logRatio F' q) (inr ℝ X X)
      ((Z.map T=densityLaw (((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)) F ∧
          V0903TimeScoreCoordinates.Domain («X»:=X) (((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)) F g) ∧
        (Z.map (A.comp T)=densityLaw ((volume:Measure X).prod (volume:Measure X)) F' ∧
          V0903TimeScoreCoordinates.Domain («X»:=X) ((volume:Measure X).prod (volume:Measure X)) F' q)) ∧
      (MemLp (fun t:((State d (m+1)×X)×X)=>yrow (η s) i R E t.1.1) 2 Z ∧
        MemLp (fun t:((State d (m+1)×X)×X)=>nrow (η s) i (deriv n s) R E t.1.1) 2 Z ∧
        MemLp (fun t:((State d (m+1)×X)×X)=>orow (η s) (deriv e s) p R E t.1.1) 2 Z) ∧
      HasDerivAt (J-J')
        ((1/2:ℝ)*((∫w,inner ℝ (u₀ (T w)) (w₀ (T w)) ∂Z)/(gain p)-
        (∫w,inner ℝ (uₓ (A (T w))) (wₓ (A (T w))) ∂Z)/(gain p))+
        ∫w,inner ℝ (u₀ (T w)-uₓ (A (T w))) (Z[(fun z=>yrow (η s) i R E z.1.1)|MeasurableSpace.comap T inferInstance] w)+
          inner ℝ (uₙ (T w)-(1/2:ℝ) • uₓ (A (T w))) (Z[(fun z=>nrow (η s) i (deriv n s) R E z.1.1)|MeasurableSpace.comap T inferInstance] w)+
          inner ℝ (w₀ (T w)-wₓ (A (T w))) (Z[(fun z=>orow (η s) (deriv e s) p R E z.1.1)|MeasurableSpace.comap T inferInstance] w) ∂Z) s := by
  intro h m i ξ prior₀ γ τ Q Q' g q
  obtain ⟨C,⟨E₀,rfl⟩,row,⟨cc,ci,sp,tr⟩,all⟩ := V0903TimeOriginalFamily.all_times D
  refine ⟨E₀,row,⟨cc,ci,sp,tr⟩,?_⟩
  intro hist step ζ P η c μ
  obtain ⟨k,ck,pk,growth,atTime⟩:=all hist step ζ
  refine ⟨k,ck,pk,?_⟩
  intro f
  constructor
  · intro s hs
    obtain ⟨tf,cf,pm,law,L,hL,U,hU,H,hH,a,ha,b,hb,germs⟩:=atTime s ⟨by linarith [hs.1],hs.2⟩
    refine ⟨law.self_of_nhds.1,tf,cf,pm,fun x=>((germs.self_of_nhds.2.2 x).1.differentiableAt),U,hU,a,ha,?_⟩
    filter_upwards [law,germs] with t lt₀ gt₀
    exact ⟨lt₀.1,gt₀.1.measurable,fun x=>⟨(mul_pos hL (exp_pos _)).le.trans (gt₀.2.2 x).2.1,(gt₀.2.2 x).2.2.1⟩⟩
  intro s hs p hp F F' T A J J' V e n z R E Z u₀ uₙ w₀ uₓ wₓ₂
  let W:=fun x=>(((1/2:ℝ) • momentum (f s) (e s) x,0),0)+
    ((yrow (η s) i R E x,nrow (η s) i (deriv n s) R E x),orow (η s) (deriv e s) p R E x)
  have s₀:0≤s:=by linarith [hs.1]
  obtain ⟨tf,cf,prob,source,L,hL,U,hU,H,hH,a,ha,b,hb,old⟩:=atTime s ⟨s₀,hs.2.le⟩
  let : IsProbabilityMeasure (μ s):=prob
  have law:=source.mono fun _ ht=>ht.1
  have pf:∀x,0<f s x:=(VisitTerminalBetaTameLogGradient.actual (f s) tf).1
  obtain ⟨mom,f4,fa,jet⟩:=V0903TimeAnalyticRead.original D hist step ζ E₀ (row 0 0) hs (f s) cf.continuous pf law.self_of_nhds
  have hM:∑j,(η s j)^2≤1/128 := (VisitStackAuxiliaryColumnIdentity.physical_mass ζ s).trans_le
    ((VisitCoefficientPhysicalPath.retained_mass D.p1 ζ s).trans (by nlinarith [mul_nonneg s₀ (sub_nonneg.mpr hs.2.le)]))
  have α:ContDiff ℝ 1 η:=contDiff_pi.2 (fun j=>contDiff_id.mul contDiff_const)
  have κ:=V0903TimeOriginalFamily.coef_jet η α.contDiffAt (hM.trans_lt (by norm_num))
  have body:VisitStackAuxiliaryTreeRestriction.body i=(0:Fin (ClockScheduledRetainedColumn.Total D.p (h+1))):=
    Fin.ext (VisitStackAuxiliaryTreeRestriction.body_phys i (show 0<physicalCount D.p h from Nat.zero_lt_succ _))
  have ei (t:ℝ):η t i=t:=by
    change t*ClockScheduledRetainedColumn.bare D.p (h+1) ζ (VisitStackAuxiliaryTreeRestriction.body i)=t
    rw [body];simp [ClockScheduledRetainedColumn.bare]
  have ds:deriv c s i.castSucc=1 := by
    have h:=(ContinuousLinearMap.proj i.castSucc).hasFDerivAt.comp_hasDerivAt s (κ.differentiableAt one_ne_zero).hasDerivAt
    have eq:(fun t=>c t i.castSucc)=_root_.id:=funext (fun t=>by simpa only [_root_.id,c,spareCompletion,Fin.snoc_castSucc] using ei t)
    exact (show HasDerivAt (fun t=>c t i.castSucc) (deriv c s i.castSucc) s from h).unique
      (by rw [eq];exact hasDerivAt_id _)
  have τpos:0<τ:=sqrt_pos.mpr (by norm_num)
  have τle:τ≤1:=sqrt_le_one.mpr (by norm_num)
  obtain ⟨rg,cg₀,lg⟩:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode τpos τle
  have tg:=VisitTerminalBetaAppendOldGaussianTame.source (E:=X) _ rg
  have cg:ContDiff ℝ 2 g:=(cg₀.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  obtain ⟨tq,cq₀,_⟩:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode
    (r:=1) zero_lt_one le_rfl
  simp only [one_pow] at tq cq₀
  let : IsProbabilityMeasure prior₀ := (SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 τpos τle D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  obtain ⟨hπ,hπ₀⟩:=HeatEquation.gaussian_density_contDiff_pos prior₀ (show (0:ℝ)<1 by norm_num)
  have lq:Q'=densityLaw ((volume : Measure X).prod (volume : Measure X)) q:=by
    dsimp only [Q',q,γ]
    rw [HeatTail.heatLaw_eq_densityLaw prior₀ (show (0:ℝ)<1 by norm_num)]
    exact VisitTerminalBetaFlatFreshLaw.actual _ _ hπ.continuous.measurable (fun x=>(hπ₀ x).le)
  obtain ⟨cV,N,hN,bV⟩:=growth s
  have sl := V0903TimeOriginalSign.actual μ s mom f _ η i hp ((ei s).symm ▸ (by linarith [hs.1] : 0<s))
    α.contDiffAt κ hM fa pf tf f4 jet law hL hU hH ha hb old V cV hN bV source.self_of_nhds.2 g q tg tq
    (cg.log (fun x=>((VisitTerminalBetaTameLogGradient.actual g tg).1 x).ne'))
    (cq₀.log (fun x=>((VisitTerminalBetaTameLogGradient.actual q tq).1 x).ne'))
  have hslot:slot (p:=D.p) (h:=h) none=i.castSucc:=Fin.ext rfl
  have sh (x:State d (m+1)):(native E₀ x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek i.castSucc (native E₀ x):=by
    rw [←hslot];exact (row 0 0 x).2.1
  have curr : V0903TimeNativeLog.current η i s (gain p) V (f s)=
      fun w:(State d (m+1)×X)×X=>W w.1.1 := by
    funext w
    have split:=V0903TimeNativeSplit.actual (d:=d) (m:=m) prior₀ τpos (native E₀) cc ci sp tr η i s p α.contDiffAt κ hM ds sh k ck pk w.1.1
    dsimp only at split
    dsimp only [V0903TimeNativeLog.current,W,e,n,E,R,z,V,f,c]
    with_reducible exact split
  let G:=fun w:(State d (m+1)×X)×X=>((yrow (η s) i R E w.1.1,nrow (η s) i (deriv n s) R E w.1.1),
    orow (η s) (deriv e s) p R E w.1.1)
  have wz:MemLp (fun w:(State d (m+1)×X)×X=>W w.1.1) 2 Z:=by
    rw [←curr]
    exact sl.2.1
  have hzJ:LipschitzWith 0 (gradient (fun _:X=>(0:ℝ))):=by simp [gradient_fun_const,LipschitzWith]
  have mom₂:MemLp (momentum (f s) (e s)) 2 (μ s):=
    ((VisitTerminalOriginalPhaseVectors.actual (μ s) mom (f s) cf pf f4 _ hzJ).1 (e s)).2.mono_exponent (by norm_num)
  have e₂:=((mom₂.comp_fst γ).comp_fst γ).continuousLinearMap_comp ((1/2:ℝ) • yinj)
  have err : MemLp G 2 Z := (wz.sub e₂).ae_eq (ae_of_all _ fun w=>by
    change W w.1.1-(1/2:ℝ) • yinj (momentum (f s) (e s) w.1.1)=G w
    simp only [W,G,yinj,comp_apply,inl_apply,Prod.smul_mk,smul_zero,add_sub_cancel_left])
  have Y₂:=err.continuousLinearMap_comp ((fst ℝ X X).comp (fst ℝ (X×X) X))
  have N₂:=err.continuousLinearMap_comp ((snd ℝ X X).comp (fst ℝ (X×X) X))
  have O₂:=err.continuousLinearMap_comp (snd ℝ (X×X) X)
  have p₀:0<p:=by linarith
  have b₀:0<gain p:=by unfold gain;positivity
  have b₂:(gain p)^2<1:=by
    change (sqrt (p/(1+p)))^2<1
    rw [sq_sqrt (by positivity)]
    exact (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨sl.1,⟨Y₂,N₂,O₂⟩,?_⟩
  apply V0903TimeProjectedSign.actual (μ s) (f s) law.self_of_nhds cf pf tf (η s) i hM b₀ b₂
    (pairDensity (E:=X) (density prior₀ (τ^2))) (density prior₀ 1) cg₀ (hπ.of_le (by norm_num))
    (VisitTerminalBetaTameLogGradient.actual _ rg).1 hπ₀ F F' _ _ _ (J-J') s (1/2)
    sl.1.1.1 sl.1.1.2 sl.1.2.1 sl.1.2.2 mom₂ Y₂ N₂ O₂
  have lG:Q=densityLaw (((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)) g:=lg
  dsimp only [J,J']
  rw [lG,lq]
  have rate:=sl.2.2
  dsimp only at rate
  rw [curr] at rate
  simp only [W,Prod.mk_add_mk,zero_add] at rate
  dsimp only [F,F',g,q,e,G,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',m] at rate ⊢
  with_reducible exact rate
end
end ColdStartV13.V0903TimeDataSign
#assert_standard_axioms ColdStartV13.V0903TimeDataSign.actual
