import ColdStartV13.V0903QuantitativePhysicalLoss
import ColdStartV13.V0903SelectedChart
import ColdStartV13.V0903QuantitativeSecondStage
import ColdStartV13.V0903QuantitativeSecondPrice
import ColdStartV13.V0903TimeAnalyticRead
import ColdStartV13.V0903ClockPhysicalUpperLaw
import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitActualTameRetained
import ColdStartV13.HeatShortTimeDrops

/-! D₂ on the same sampled physical tape, bounded by the literal Ω
upper integrand at the shifted precision p+2. This holds for the single
selected likelihood for all s, with no LSI, score, KL, or area hypotheses. -/
namespace ColdStartV13.V0903QuantitativeSecondSource
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots VisitController
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitOuterArithmetic (sampleLength)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take measurable_take)
open VisitActualNativeMomentumEnergy (observedMark)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open private strongConvex_of_hessian from ColdStartV13.GibbsLowerCurvatureTransport
open VisitTerminalBetaPhysicalKeepRead (after)
open scoped ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

set_option maxHeartbeats 1200000 in
theorem actual {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀x,0<k x)
    (v:Fin (M D.p (D.H-1))→ℝ) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let J:=smoothedPotential prior r
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let m:=physicalCount D.p h+Wn D.p h
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let low:=lo (fun z:State d (m+1)=>z.1) (fun z i=>peek i.castSucc z) (peek (Fin.last m)) η i 0 p
    let R':=(prior'.prod γ).prod γ
    let K₀:=klDiv (P.map low) R'
    let Kₓ:=klDiv (P.map (after (E:=X) (1/2) ∘ low)) ((heatLaw prior 1).prod γ)
    let β:=precisionGain (p+2)
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    K₀≠⊤ ∧ Kₓ≠⊤ ∧ 0≤K₀.toReal-Kₓ.toReal ∧ ENNReal.ofReal (K₀.toReal-Kₓ.toReal)≤
      V0903QuantitativeOmega.native D H Λ ζ C₀ C J k s (p+2) v := by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ γ P low R' K₀ Kₓ β lk
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,⟨T,rfl⟩,rows,geom,all⟩:=V0903TimeOriginalFamily.all_times D
  have cE:VisitTerminalFullArrayPack.native T=C:=Equiv.ext fun x=>congrFun
    ((V0903SelectedChart.actual D.frame D.p1 0 0 _ T rfl (rows 0 0)).trans ec.symm) x
  rw [cE] at geom
  obtain ⟨cc,ic,sp,tr⟩:=geom
  let u:=VisitStackAuxiliaryColumnIdentity.physicalCoeffs ζh s
  have er:u=η:=VisitStackAuxiliaryCompactColumn.literal ζh g₁ g₂
  have eμ:μ=(V0903TimeOriginalFamily.fill Λ (spareCompletion u)).map C:=
    congrArg (fun A=>Measure.map C A) (V0903TimeOriginalFamily.sampled D hist step time g₁ g₂ ζh)
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  have hs':s∈Ico (1/32:ℝ) (1/16):=KineticSourceClockSelector.sampleLength_mem_Ico g₁ g₂
  obtain ⟨kOld,_,_,_,family⟩:=all hist step ζh
  let f:=obs (VisitTerminalFullArrayPack.native T) (raw kOld (spareCompletion u))
  obtain ⟨tf,reg,prob,near,_⟩:=family s hs
  have law₀:(V0903TimeOriginalFamily.fill Λ (spareCompletion u)).map (VisitTerminalFullArrayPack.native T)=
      densityLaw (vol d (m+1)) f:=near.self_of_nhds.1
  have pμ:μ=(V0903TimeOriginalFamily.fill Λ (spareCompletion u)).map (VisitTerminalFullArrayPack.native T):=by
    rw [cE];exact eμ
  let : IsProbabilityMeasure μ:=pμ.symm ▸ prob
  have lf:μ=densityLaw (vol d (m+1)) f:=pμ.trans law₀
  have pf:∀y,0<f y:=(VisitTerminalBetaTameLogGradient.actual _ tf).1
  obtain ⟨oldM,h4,df,jets⟩:=V0903TimeAnalyticRead.original D hist step ζh T (rows 0 0) hs' f reg.continuous pf law₀
  rw [←pμ] at oldM h4
  have hη:∑j,(η j)^2≤1/128:=by
    rw [←er]
    exact (VisitStackAuxiliaryColumnIdentity.physical_mass ζh s).trans_le
      ((VisitCoefficientPhysicalPath.retained_mass D.p1 ζh s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]))
  have hp':10≤p+2:=by linarith
  let b:=observedColumn (spareCompletion η) (Fin.last m) β
  have eb:b=column ζh s (p+2):=by
    change observedColumn (spareCompletion η) (Fin.last m) β =
      observedColumn (spareCompletion u) (Fin.last m) β
    rw [er]
  let g:=obs C (raw k b)
  have fd:=VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ H hs hp' k hk pk lk C cc ic
  have cg:ContDiff ℝ 2 g:=by dsimp only [g];rw [eb];exact fd.2.1
  have pg:∀z,0<g z:=by dsimp only [g];rw [eb];exact fd.2.2
  have upper:=V0903ClockPhysicalUpperLaw.actual Λ D.p1 ζ H hs hp' k hk pk lk C cc ic sp tr
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r]; exact Real.sqrt_le_one.mpr (by norm_num)
  have hsc:r^2+(1/2:ℝ)^2=1:=by dsimp [r];rw [sq_sqrt (by norm_num)];ring
  let cv:=SmoothGibbsCurvature.v13_normalized_posterior_curvature D.hk D.pars.1 hr hr' D.hsc
    D.hU.differentiable_one D.hlip D.x₀ D.hmode
  let : IsProbabilityMeasure prior:=cv.1
  have hπ':=HeatShortTimeDrops.heatLaw_eq_gibbs_smoothed prior (sq_pos_of_pos hr)
  rw [sqrt_sq hr.le] at hπ'
  obtain ⟨dj,_,_,_,iz,lj,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have haκ : 0≤D.a/(D.κ+D.a) :=
    div_nonneg D.pars.1.le (by linarith only [D.hk,D.pars.1])
  have cj:ConvexOn ℝ Set.univ J:=strongConvexOn_zero.mp
    ((strongConvex_of_hessian (dj.of_le (by norm_num)) cv.2.1).mono haκ)
  obtain ⟨_,_,sref,ff,fx⟩:=V0903QuantitativePhysicalLoss.actual μ oldM f lf (df.of_le (by simp)) pf tf
    η i hη prior hr (by norm_num : 0≤(1/2:ℝ)) hsc (by linarith : 0<p)
  obtain ⟨loss,eq,gap⟩:=V0903QuantitativeSecondStage.actual μ oldM f lf df pf tf h4
    (fun j=>(j+1)*j) (fun j=>by obtain ⟨K,hK,u⟩:=jets j;exact ⟨K,by linarith,u⟩)
    η i hη hp J (dj.of_le (by norm_num)) cj iz lj (1/2)
  change klDiv (P.map low) (((gibbs J).prod γ).prod γ)=
    klDiv (P.map (after (E:=X) (1/2) ∘ low)) ((((gibbs J).prod γ).prod γ).map (after (E:=X) (1/2)))+loss at eq
  rw [←hπ'.2,sref] at eq
  change K₀=Kₓ+loss at eq
  have hK₀ : K₀≠⊤ := ff
  have hsum : Kₓ+loss≠⊤ := fun ht => hK₀ (eq.trans ht)
  have fl : loss≠⊤ := (ENNReal.add_ne_top.mp hsum).2
  have dif:K₀.toReal-Kₓ.toReal=loss.toReal:=by rw [eq,ENNReal.toReal_add fx fl];ring
  refine ⟨ff,fx,by rw [dif];exact ENNReal.toReal_nonneg,?_⟩
  rw [dif,ENNReal.ofReal_toReal fl]
  have price:=V0903QuantitativeSecondPrice.actual μ oldM f (df.of_le (by simp)) pf lf h4 J
    (dj.of_le (by norm_num)) lj η i hη hp' k hk pk C cc ic sp tr
  have p':=price (by
    rw [eμ,←er]
    exact upper)
  apply (gap.trans p').trans
  let U':=fun y=>VisitStackAuxiliaryBPObservedMarks.U (g ∘ VisitTerminalActualUpperLaw.unpack) J (pack y)
  let E':=V0903QuantitativeArray.E g J k (p+2) b C
  let F:=fun y:State d (m+1)=>ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2)
  have mark:=VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark (p+2) b C ic.continuous k hk pk
  have ma:Continuous (V0903QuantitativeResidual.array (X:=X) (A:=VisitArrayConditioning.ArraySpace (m+1) d)):=by
    unfold V0903QuantitativeResidual.array;fun_prop
  have me:Measurable E':=(ma.measurable.comp (measurable_fderiv ℝ _)).sub ((VisitArrayConditioning.lift _).continuous.comp mark).measurable
  have mu:Measurable U':=(VisitStackAuxiliaryBPObservedMarks.U_continuous _ (cg.comp (VisitTerminalActualUpperLaw.equiv d m).symm.contDiff)
    (fun z=>pg _) J (dj.of_le (by norm_num))).measurable.comp (VisitTerminalActualUpperLaw.equiv d m).continuous.measurable
  have mf:Measurable F:=((mu.norm.pow_const 2).add (me.norm.pow_const 2)).ennreal_ofReal
  have eg:densityLaw (vol d (m+1)) g=(wide Λ ζ s (p+2)).map (C ∘ take H):=by
    dsimp only [g];rw [eb]
    exact (VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ H hs hp' k hk pk lk C cc ic).1.symm
  change (∫⁻y,F y ∂densityLaw (vol d (m+1)) g)≤_
  rw [eg,lintegral_map mf (cc.continuous.measurable.comp (measurable_take H))]
  apply lintegral_mono
  intro w
  dsimp only [F,U',E',g,V0903QuantitativeOmega.native,Function.comp_apply]
  rw [congrFun es (take H w),eb]
  exact le_add_of_nonneg_right bot_le
end
end ColdStartV13.V0903QuantitativeSecondSource
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondSource.actual
