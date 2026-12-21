import ColdStartV13.V0903QuantitativeOmegaSelected
import ColdStartV13.V0903QuantitativeTimeToPhysical
import ColdStartV13.V0903TimeDataTerminal

/-! The s-velocity bill at the actual incoming phase, all-one reduction,
root read and native before-refresh kernel. The cutoff budget is supplied
by the same selected likelihood as the differentiable terminal family:
it is no longer an input hypothesis. -/
namespace ColdStartV13.V0903QuantitativeTimeOriginalBill
open Set Real MeasureTheory ProbabilityTheory
open VisitNativeAncestralDensity (State vol)
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitTerminalFullArrayPack (native)
open VisitTerminalAllNodeTape (B)
open VisitJointPhaseWhite (Joint)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open V0903TimeOriginalFamily (fill)
open V0903TimeUnitEndpoint (unit)
open V0903PhysicalNextLaw (rootRow)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open VisitTerminalNativeTail (Kex)
open VisitTerminalAllMarkOmega (budget charge)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastLengths)
open GibbsCurvature (gibbs scaledPotential)
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open RelativeDeBruijn (densityLaw)
open VisitLengthDensity (lo hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open V0903QuantitativeTerminalMeans (full low)
open V0903QuantitativeRefresh (before)
open scoped ENNReal ContDiff
noncomputable section

theorem actual : ∃ Amin : ℕ,∀{d:ℕ}[Nontrivial (Space d)](D:Data d),Amin≤D.A→0<d→
    let X:=Space d
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let prior:=gibbs (scaledPotential D.U D.a)
    let ν:=heatLaw prior 1
    let J₀:=smoothedPotential prior 1
    let J₁:=smoothedPotential prior (sqrt (1-(1/2:ℝ)^2))
    let η:=physicalCoeffs (unit D.p h)
    let c:=fun s=>spareCompletion (η s)
    let i:=rootRow D.p h
    ∃ E:B D.p h d≃B D.p h d,
      (⇑(native E)=chartMap D.frame 0 0) ∧ ContDiff ℝ 3 (native E) ∧ ContDiff ℝ 3 (native E).symm ∧
      ∀(hist:ℕ→ℝ×ℝ)(step:ℕ),
      let Λ:=phaseLaw D.frame h ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
      let μ:=fun s=>(fill Λ (c s)).map (native E)
      let ℓ:=law d step
      ∃ (P kOld:Joint X→ℝ),
        (Λ.map (WithLp.toLp 2)=densityLaw volume P ∧ ContDiff ℝ 2 P ∧ ∀z,0<P z) ∧
        ContDiff ℝ 2 kOld ∧ (∀z,0<kOld z) ∧
        let I:=ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
        let K:=Kex Λ ν
        let e:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+K.toReal))
        let bill:=4*((((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
          ENNReal.ofReal D.a*budget D step Λ ν I)+I)
        let cap:=4*(ENNReal.ofReal (D.q⁻¹^577)*(1+K)+I)
        let t:=4*(D.a*(1/2:ℝ))^2
        let f:=fun s=>obs (native E) (raw kOld (c s))
        let A:=fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun _=>0)
        let Q:=fun s=>before D h ξ (step+1) (pastLengths (step+1) hist,s)
        (∀s∈Ioo lo hi,μ s=densityLaw (vol d (M D.p h)) (f s) ∧
          VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
          ∀x,DifferentiableAt ℝ (fun u=>f u x) s) ∧
        (∀s∈Ioo lo hi,ExponentialSquareMoment.HasMoment (μ s) ∧
          VisitPostChartFourthTransport.fourth (μ s) (f s)≠⊤) ∧
        AEStronglyMeasurable (fun s=>full D.L (μ s) (f s) J₁ (η s)) ℓ ∧
        AEStronglyMeasurable (fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun p=>1/p)) ℓ ∧
        AEStronglyMeasurable A ℓ ∧ Integrable (A-Q) ℓ ∧ AEStronglyMeasurable Q ℓ ∧
        ENNReal.ofReal (∫s,A s-Q s ∂ℓ)≤
          2*(ENNReal.ofReal (cutoffConstant D.L)*(V0903TimeSurvivalReceiver.factor D.L t*(bill+e))+
            ENNReal.ofReal (tailConstant D.L)*((V0903TimeSurvivalReceiver.factor D.L t*(cap+e))*ENNReal.ofReal hi)):=by
  obtain ⟨a,core⟩:=V0903QuantitativeOmegaSelected.actual
  refine ⟨a,?_⟩
  intro d _ D hA hd X h ξ prior ν J₀ J₁ η c i
  obtain ⟨H,C₀,C,es,ec,stock⟩:=core D hA
  obtain ⟨C',⟨E,rfl⟩,rows,dE,_⟩:=V0903TimeOriginalFamily.all_times D
  have ec':⇑(native E)=chartMap D.frame 0 0:=V0903SelectedChart.actual D.frame D.p1 0 0 _ E rfl (rows 0 0)
  have eq:C=native E:=Equiv.ext fun x=>congrFun ((ec 0 0).trans ec'.symm) x
  subst C
  refine ⟨E,ec',dE.1,dE.2.1,?_⟩
  intro hist step Λ _ μ ℓ
  obtain ⟨P,k,lP,hk,budgetP⟩:=stock hist step
  let I:=ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
  let K:=Kex Λ ν
  let ζ:Reduction D.p D.H:=H.symm ▸ unit D.p h
  let ζ':Reduction D.p (h+1):=H ▸ ζ
  have undo {a b:ℕ}(e:a=b)(q:Reduction D.p b):
      (e ▸ (show Reduction D.p a from e.symm ▸ q):Reduction D.p b)=q:=by cases e;rfl
  have uζ:(H ▸ ζ:Reduction D.p (h+1))=unit D.p h:=undo H (unit D.p h)
  let v:=V0903ClockPhysicalAxes.billVector ζ'
  have v₀:∀ s∈Icc (0:ℝ) (1/16),∀p:ℝ,10≤p→∑j,(v j)^2≤4:=
    fun _ _ _ _=>(V0903ClockPhysicalAxes.bill_mass D.p1 ζ').trans (by norm_num)
  obtain ⟨surv,rough⟩:=budgetP ζ (fun _ _=>v) v₀
  have Ke:ENNReal.ofReal K.toReal=K:=ENNReal.ofReal_toReal (by dsimp only [K,Kex];exact ENNReal.ofReal_ne_top)
  have Ie:ENNReal.ofReal I.toReal=I:=ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  have hq:0≤D.q⁻¹^577:=pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _
  have hK:0≤1+K.toReal:=add_nonneg zero_le_one ENNReal.toReal_nonneg
  have bound:ENNReal.ofReal (4*(D.q⁻¹^577*(1+K.toReal)+I.toReal))=4*(ENNReal.ofReal (D.q⁻¹^577)*(1+K)+I):=by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
      ENNReal.ofReal_add (mul_nonneg hq hK) ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul hq,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,Ke,Ie,
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have fromTime:=V0903TimeDataTerminal.actual D hd H C₀ (native E) ec' es hist step ζ k I.toReal K.toReal
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg step _ hk (fun s hs p hp=>by
      rw [bound]
      have hs₀:(0:ℝ)≤s:=(show (0:ℝ)≤lo by norm_num [lo]).trans hs.1.le
      exact rough s ⟨hs₀,hs.2.le⟩ p hp) surv
  dsimp only at fromTime
  simp only [uζ] at fromTime
  obtain ⟨kOld,ck,pk,source,reads,_,_,fixed,joint,signed⟩:=fromTime
  refine ⟨P,kOld,lP,ck,pk,?_⟩
  intro I' K' e bill cap t f A Q
  have src(s:ℝ)(hs:s∈Ioo lo hi):=source s ⟨hs.1.le,hs.2.le⟩
  have data(s:ℝ)(hs:s∈Ioo lo hi):μ s=densityLaw (vol d (M D.p h)) (f s) ∧
      VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s) ∧
      ∀x,DifferentiableAt ℝ (fun u=>f u x) s:=by
    obtain ⟨a,b,c,d,e,_⟩:=src s hs;exact ⟨a,b,c,d,e⟩
  obtain ⟨inte,ident⟩:=V0903QuantitativeTimeToPhysical.actual D hist step E rows f _ _
    (fun s hs=>⟨(data s hs).1,(data s hs).2.1,(data s hs).2.2.1,(data s hs).2.2.2.1⟩)
    (fun s hs=>reads s ⟨hs.1.le,hs.2⟩) fixed joint
  have marker:Measurable (fun s:Ioo lo hi=>A s):=(V0903QuantitativeTerminalMeans.actual D hist step
    (unit D.p h) E (rows 0 0) dE.1 i f (fun _=>0) measurable_const data).2
  have mA:=V0903QuantitativeBorelLength.support ℓ (Ioo lo hi) measurableSet_Ioo
    (V0903TimeJointDomain.length_support d step) A marker
  have mQ:AEStronglyMeasurable Q ℓ:=by
    have e:Q=A-(A-Q):=by abel
    rw [e];exact mA.sub inte.aestronglyMeasurable
  have four(s:ℝ)(hs:s∈Ioo lo hi):ExponentialSquareMoment.HasMoment (μ s) ∧
      VisitPostChartFourthTransport.fourth (μ s) (f s)≠⊤:=by
    have d:=data s hs
    obtain ⟨qm,h₄,_,_⟩:=V0903TimeAnalyticRead.original D hist step (unit D.p h) E (rows 0 0)
      ⟨hs.1.le,hs.2⟩ (f s) d.2.2.1.continuous (VisitTerminalBetaTameLogGradient.actual _ d.2.1).1 d.1
    exact ⟨qm,h₄⟩
  obtain ⟨mhi,mdi⟩:=V0903QuantitativeTerminalMeans.actual D hist step (unit D.p h) E (rows 0 0) dE.1 i f
    (fun p=>1/p) (measurable_const.div measurable_id) data
  have ae(F:ℝ→ℝ)(mF:Measurable fun s:Ioo lo hi=>F s):AEStronglyMeasurable F ℓ:=
    V0903QuantitativeBorelLength.support ℓ _ measurableSet_Ioo (V0903TimeJointDomain.length_support d step) F mF
  refine ⟨data,four,ae _ mhi,ae _ mdi,mA,inte,mQ,?_⟩
  exact (le_of_eq (congrArg ENNReal.ofReal ident)).trans (by
    simpa only [bound, rootRow, V0903TimePhysicalKL.keptRead, ContinuousLinearMap.comp_apply] using signed)
end
end ColdStartV13.V0903QuantitativeTimeOriginalBill
#assert_standard_axioms ColdStartV13.V0903QuantitativeTimeOriginalBill.actual
