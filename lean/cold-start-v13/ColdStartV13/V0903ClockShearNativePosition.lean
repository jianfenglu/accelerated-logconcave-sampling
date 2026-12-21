import ColdStartV13.V0903ClockShearReassociate
import ColdStartV13.V0903ClockShearDifference
import ColdStartV13.V0903ClockLowerSkew
import ColdStartV13.V0903ClockShearPaid
import ColdStartV13.V0903ClockPhysicalReadSame
import ColdStartV13.V0903QuantitativeSecondStage
import ColdStartV13.V0903QuantitativePhysicalLoss
import ColdStartV13.V0903TimeAnalyticRead
import ColdStartV13.V0903OriginalReference
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.HeatShortTimeDrops

/-! For the two normalized Haar densities of the actual physical time
calculation, establish both estimates needed by the shifted Ω bracket.
The unsmoothed input potential and the heat times are exactly those
of Data; neither a posterior score identification nor a KL comparison
is assumed. -/
namespace ColdStartV13.V0903ClockShearNativePosition
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek)
open VisitTerminalOriginalPhaseVectors (position momentum)
open VisitTerminalCalibratedDirect (hi lo)
open VisitTerminalPaddedFrame (act ncol ldir rho)
open VisitTerminalRankLift (gain)
open VisitTerminalFixedHClock (noiseSD)
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitTerminalProjectedLaw (cost)
open VisitFiniteGaussianProjection (TameRatio)
open ExponentialSquareMoment (HasMoment)
open VisitComplementDensity (pairDensity stdDensity stdDensity_pos)
open V0903TimeScoreCoordinates (Domain mark)
open V0903TimeProjectedSign (yinj ninj)
open V0903ClockShearVector (spatial)
open V0903QuantitativeLowerScore (vector)
open V0903TimePhysicalKL (fullRead)
open RelativeDeBruijn (densityLaw logRatio)
open GaussianConvolution (smoothedPotential)
open HeatEquation (density)
open HeatTail (heatLaw)
open GibbsCurvature (gibbs scaledPotential)
open ClockScheduledHstarPrice (Data)
open private strongConvex_of_hessian from ColdStartV13.GibbsLowerCurvatureTransport
open scoped ContDiff ENNReal Gradient
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "B" => (X×X)×X
local notation "O" => X×(X×X)
local notation "Q" => X×X
local notation "γ" => stdGaussian X

set_option maxHeartbeats 1450000 in
theorem actual (D:Data d)(hd:0<d)(μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)(cf:ContDiff ℝ ω f)(pf:∀z,0<f z)(tf:TameRatio f 1)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (jf:∀j,∃K≥1,∀z,‖iteratedFDeriv ℝ j f z‖≤K*(1+‖z‖)^((j+1)*j)*f z)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (F:B→ℝ)(F':Q→ℝ):
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let vol₀:=ν.prod (volume:Measure X)
    let b:=gain p
    let T:=fullRead (d:=d) η i b
    let A:=after (E:=X) (1/2)
    let P:=(μ.prod γ).prod γ
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    let Q₀:=((heatLaw prior (r^2)).prod γ).prod γ
    let Q₁:=(heatLaw prior 1).prod γ
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior (r^2)))
    let q:=pairDensity (E:=X) (density prior 1)
    let N:=(P.map T).map A
    let K₀:=klDiv (P.map T) Q₀
    let K₁:=klDiv N Q₁
    let loss:=ENNReal.ofReal (K₀.toReal-K₁.toReal)
    let H:=hi (fun y:S=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η (p+2)
    let M:=fun y:S=>momentum f (ncol η i) y-(1/2:ℝ) • position f J y
    P.map T=densityLaw vol₀ F → Domain («X»:=X) vol₀ F g →
    N=densityLaw ν F' → Domain («X»:=X) ν F' q →
    (∫⁻x,ENNReal.ofReal (‖mark (logRatio F' q) (inl ℝ X X) x‖^2) ∂N)≤
      2*ENNReal.ofReal (cost (μ.prod γ) H (position f J ∘ Prod.fst))+
        ENNReal.ofReal (4*(D.a*(1/2))^2)*loss ∧
    loss≤ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) H (M ∘ Prod.fst)) ∧
    (let u:=mark (logRatio F g) yinj
     let n:=mark (logRatio F g) ninj
     let x:=mark (logRatio F' q) (inl ℝ X X) ∘ A
     let C:=ENNReal.ofReal (cost (μ.prod γ) H (position f J ∘ Prod.fst))
     (∫⁻z,ENNReal.ofReal (‖u z-x z‖^2+‖n z-(1/2:ℝ) • x z‖^2) ∂P.map T)≤
       3*C+3*(2*C+ENNReal.ofReal (4*(D.a*(1/2))^2)*loss)+
         2*ENNReal.ofReal (cost (μ.prod γ) H (M ∘ Prod.fst))) ∧
    0≤K₀.toReal-K₁.toReal:=by
  intro ν vol₀ b T A P prior r J Q₀ Q₁ g q N K₀ K₁ loss H M lF dF lN dN
  let :Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have rh:0<r:=sqrt_pos.mpr (by norm_num)
  have rl:r≤1:=sqrt_le_one.mpr (by norm_num)
  have rc:r^2+(1/2:ℝ)^2=1:=by dsimp only [r];rw [sq_sqrt (by norm_num)];ring
  have hv:=SmoothGibbsCurvature.v13_normalized_posterior_curvature D.hk D.pars.1 rh rl
    D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode
  let :IsProbabilityMeasure prior:=hv.1
  obtain ⟨dj,ef,_,_,iz,lj,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip
    D.x₀ D.hmode rh rl
  have haκ : 0≤D.a/(D.κ+D.a) :=
    div_nonneg D.pars.1.le (by linarith only [D.hk,D.pars.1])
  have cv:ConvexOn ℝ univ J:=strongConvexOn_zero.mp
    ((strongConvex_of_hessian (dj.of_le (by norm_num)) hv.2.1).mono haκ)
  have gJ:=HeatShortTimeDrops.heatLaw_eq_gibbs_smoothed prior (sq_pos_of_pos rh)
  rw [sqrt_sq rh.le] at gJ
  let :IsProbabilityMeasure (heatLaw prior (r^2)):=HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let low:=lo (fun y:S=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η i 0 p
  have tl:(T:_→_)=low:=V0903ClockPhysicalReadSame.actual η i (by linarith)
  obtain ⟨_,_,qr,ff,fx⟩:=V0903QuantitativePhysicalLoss.actual μ hm f lf (cf.of_le (by simp)) pf tf η i mass prior rh
    (by norm_num : (0:ℝ)≤1/2) rc (by linarith : 0<p)
  have la:N=P.map (A ∘ low):=by change (P.map T).map A=_;rw [Measure.map_map A.continuous.measurable T.continuous.measurable,tl]
  have ff':K₀≠⊤:=by dsimp only [K₀];rw [tl];exact ff
  have fx':K₁≠⊤:=by dsimp only [K₁];rw [la];exact fx
  obtain ⟨δ,eq,dCost⟩:=V0903QuantitativeSecondStage.actual μ hm f lf cf pf tf h4
    (fun j=>(j+1)*j) (fun j=>by obtain ⟨K,hK,u⟩:=jf j;exact ⟨K,zero_le_one.trans hK,u⟩)
    η i mass hp J (dj.of_le (by norm_num)) cv iz lj (1/2)
  change klDiv (P.map low) (((gibbs J).prod γ).prod γ)=
    klDiv (P.map (A ∘ low)) ((((gibbs J).prod γ).prod γ).map A)+δ at eq
  rw [←gJ.2,qr,←tl] at eq
  have ed:K₀=K₁+δ:=by simpa only [K₀,K₁,la,←tl] using eq
  have fd:δ≠⊤:=(ENNReal.add_ne_top.mp (ed ▸ ff')).2
  have dReal:K₀.toReal-K₁.toReal=δ.toReal:=by rw [ed,ENNReal.toReal_add fx' fd];ring
  have hδ:loss=δ:=(congrArg ENNReal.ofReal dReal).trans (ENNReal.ofReal_toReal fd)
  have nl:0≤K₀.toReal-K₁.toReal:=dReal.symm ▸ ENNReal.toReal_nonneg
  obtain ⟨tg₀,cg₀,lg⟩:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode rh rl
  have tg:TameRatio g 1:=VisitTerminalBetaAppendOldGaussianTame.source _ tg₀
  have cg:ContDiff ℝ 2 g:=(cg₀.comp contDiff_fst).mul (VisitComplementDensity.stdDensity_contDiff.comp contDiff_snd)
  obtain ⟨tq,cq,_⟩:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode (r:=1) zero_lt_one le_rfl
  simp only [one_pow] at tq cq
  obtain ⟨hπ,hπ₀⟩:=HeatEquation.gaussian_density_contDiff_pos prior (show (0:ℝ)<1 by norm_num)
  have lq:Q₁=densityLaw ν q:=by
    dsimp only [Q₁,q]
    rw [HeatTail.heatLaw_eq_densityLaw prior (show (0:ℝ)<1 by norm_num)]
    exact VisitTerminalBetaFlatFreshLaw.actual _ _ hπ.continuous.measurable (fun x=>(hπ₀ x).le)
  let e: B≃ᵐO:=MeasurableEquiv.prodAssoc
  let E:=V0903ClockShearReassociate.right («X»:=X)
  let U:=V0903QuantitativeLowerScore.kept (d:=d) (ncol η i) (act η) b (noiseSD ((rho η)⁻¹^2) 0 p)
  let L:=V0903ClockShearScoreRegression.retain (E:=X) («O»:=X) (1/2)
  let ν':=(volume:Measure X).prod ν
  have reads:(U:_→_)=e ∘ T:=by
    funext z
    have k:=VisitTerminalFrozenSide.readout (act η) (ldir η) (ncol η i) ((rho η)⁻¹^2) p 0 z.1 z.2
    have h:=VisitTerminalOriginalReadSameLo.actual η i 0 p z
    have proj:VisitTerminalReadGeometry.path (ldir η) (act η) ((rho η)⁻¹^2) p 0=(b • act η,noiseSD ((rho η)⁻¹^2) 0 p):=by
      simp only [VisitTerminalReadGeometry.path,zero_smul,add_zero];rfl
    rw [proj] at k
    rw [tl]
    exact k.trans (congrArg e h)
  have mapU:P.map U=(P.map T).map e:=by rw [reads,←Measure.map_map e.measurable T.continuous.measurable]
  have lp:P.map U=densityLaw ν' (F ∘ E.symm):=by
    rw [mapU,lF];exact V0903ClockShearReassociate.law volume F dF.2.1.continuous.measurable
  have lg₀ : Q₀=densityLaw vol₀ g := lg
  have q0:Q₀.map e=densityLaw ν' (g ∘ E.symm):=by
    rw [lg₀];exact V0903ClockShearReassociate.law volume g cg.continuous.measurable
  have refLaw:densityLaw ν' (g ∘ E.symm)=(gibbs J).prod ((γ).prod γ):=by
    calc
      _ = Q₀.map e := q0.symm
      _ = (heatLaw prior (r^2)).prod (Measure.prod γ γ) := (measurePreserving_prodAssoc _ _ _).map_eq
      _ = _ := congrArg (fun a : Measure X=>a.prod (Measure.prod γ γ)) gJ.2
  have se:⇑L ∘ ⇑e=A:=rfl
  have lowShear:(densityLaw ν' (F ∘ E.symm)).map L=N:=by
    rw [←lp,mapU,Measure.map_map L.continuous.measurable e.measurable,se]
  have refShear:(densityLaw ν' (g ∘ E.symm)).map L=Q₁:=by
    rw [←q0,Measure.map_map L.continuous.measurable e.measurable,se];exact qr
  let :IsProbabilityMeasure (P.map T):=(Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  have kl:klDiv (densityLaw ν' (F ∘ E.symm)) (densityLaw ν' (g ∘ E.symm))=K₀:=by
    rw [←lp,mapU,←q0]
    change klDiv ((P.map T).map e) (Q₀.map e)=klDiv (P.map T) Q₀
    refine le_antisymm (klDiv_map_le (P.map T) Q₀ e.measurable) ?_
    have back := klDiv_map_le ((P.map T).map e) (Q₀.map e) e.symm.measurable
    simpa only [Measure.map_map e.symm.measurable e.measurable,MeasurableEquiv.symm_comp_self,Measure.map_id] using back
  have mv:V0903TimePhysicalKL.moved (fun _=>μ) (fun _=>η) i b 0=P.map T:=
    congrArg P.map (funext (fun z=>(V0903TimePhysicalKL.fullRead_apply η i b z).symm))
  obtain ⟨_,K,hK,t,bt⟩:=V0903TimeAnalyticRead.retained μ f lf cf pf tf jf η i mass hp F dF.2.1.continuous dF.1 (mv.trans lF)
  let H₀:=fun z:Q=>stdDensity z.1*stdDensity z.2
  have fac(y:X)(w:Q):(g ∘ E.symm) (y,w)=H₀ w*exp (-J y):=by
    dsimp only [g,E,V0903ClockShearReassociate.right,Function.comp_apply,pairDensity,H₀]
    change density prior (r^2) y*stdDensity w.1*stdDensity w.2=_*exp (-J y)
    rw [ef];ring
  have price:=V0903ClockShearPaid.observed μ hm f lf (cf.of_le (by simp)) pf h4 η i mass hp J
    (dj.of_le (by norm_num)) cv iz (show 0<(⟨D.a,D.pars.1.le⟩:NNReal) from D.pars.1) lj
    (F ∘ E.symm) (g ∘ E.symm) (dF.2.1.comp E.symm.toContinuousLinearEquiv.contDiff) (fun z=>dF.1 _)
    (cg.comp E.symm.toContinuousLinearEquiv.contDiff) (fun z=>(VisitTerminalBetaTameLogGradient.actual g tg).1 _)
    (V0903ClockShearReassociate.tame g tg) H₀ (fun w=>mul_pos (stdDensity_pos _) (stdDensity_pos _)) fac hK t
    (V0903ClockShearReassociate.slope (log ∘ F) ((dF.2.1.log (fun w=>(dF.1 w).ne')).differentiable (by norm_num)) t bt)
    F' q cq (VisitTerminalBetaTameLogGradient.actual q tq).1 tq lp refLaw (lowShear.trans lN) (refShear.trans lq) dN (kl ▸ ff')
  rw [kl,←lN,←lq] at price
  refine ⟨price,hδ.symm ▸ dCost,?_,nl⟩
  intro u n x C
  let Z:=F ∘ E.symm
  let V:=vector Z J (1/2)
  let Y:=fun w:O=>spatial Z w+gradient J w.1
  have hZ:ContDiff ℝ 2 Z:=dF.2.1.comp E.symm.toContinuousLinearEquiv.contDiff
  have bZ(w:O):‖fderiv ℝ (log ∘ Z) w‖≤K*(1+‖w‖)^t:=
    V0903ClockShearReassociate.slope (log ∘ F) ((dF.2.1.log (fun y=>(dF.1 y).ne')).differentiable (by norm_num)) t bt w
  have up:=V0903ClockLowerPosition.energy μ hm f lf (cf.of_le (by simp)) pf h4 η i mass hp Z hZ
    (fun w=>dF.1 _) J (dj.differentiable (by norm_num)) lj hK t bZ lp
  have np:=V0903ClockLowerSkew.energy μ hm f lf (cf.of_le (by simp)) pf h4 η i mass hp (1/2:ℝ) Z hZ
    (fun w=>dF.1 _) J (dj.differentiable (by norm_num)) lj hK t bZ lp
  have mY:Measurable Y:=((InnerProductSpace.toDual ℝ X).symm.continuous.measurable.comp
    (((compL ℝ X O ℝ).flip (inl ℝ X Q)).continuous.measurable.comp (measurable_fderiv ℝ _))).add (lj.continuous.measurable.comp measurable_fst)
  have mV:Measurable V:=(InnerProductSpace.toDual ℝ X).symm.continuous.measurable.comp
    (((compL ℝ X O ℝ).flip (VisitTerminalSecondProjectionActual.Q («O»:=X) (1/2:ℝ))).continuous.measurable.comp (measurable_fderiv ℝ _))
  have uj(z:B):u z=Y (e z):=V0903ClockShearDifference.position F (dF.2.1.differentiable (by norm_num)) dF.1 (density prior (r^2)) J (dj.differentiable (by norm_num)) (fun y=>(ef y).symm) z
  have nj(z:B):n z-(1/2:ℝ) • u z=V (e z):=V0903ClockShearDifference.skew F (dF.2.1.differentiable (by norm_num)) dF.1 (density prior (r^2)) J (dj.differentiable (by norm_num)) (fun y=>(ef y).symm) z (1/2)
  change (∫⁻w,ENNReal.ofReal (‖Y w‖^2) ∂P.map U)≤_ at up
  change (∫⁻w,ENNReal.ofReal (‖V w‖^2) ∂P.map U)≤_ at np
  rw [mapU,lintegral_map (mY.norm.pow_const 2).ennreal_ofReal e.measurable] at up
  rw [mapU,lintegral_map (mV.norm.pow_const 2).ennreal_ofReal e.measurable] at np
  simp_rw [←uj] at up
  simp_rw [←nj] at np
  have mx:Measurable (mark (logRatio F' q) (inl ℝ X X)):=(V0903TimeScoreCoordinates.continuous_mark _ dN.2.2.1 _).measurable
  change (∫⁻w,ENNReal.ofReal (‖mark (logRatio F' q) (inl ℝ X X) w‖^2) ∂(P.map T).map A)≤_ at price
  rw [lintegral_map (mx.norm.pow_const 2).ennreal_ofReal A.continuous.measurable] at price
  have z:=V0903ClockShearDifference.energy (P.map T) u n x
    (V0903TimeScoreCoordinates.continuous_mark _ dF.2.2.1 _).measurable
    (V0903TimeScoreCoordinates.continuous_mark _ dF.2.2.1 _).measurable
  exact z.trans (add_le_add (add_le_add (mul_le_mul_right up 3) (mul_le_mul_right price 3)) (mul_le_mul_right np 2))
end
end ColdStartV13.V0903ClockShearNativePosition
#assert_standard_axioms ColdStartV13.V0903ClockShearNativePosition.actual
