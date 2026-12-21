import ColdStartV13.V0903QuantitativeNativePriceMeans
import ColdStartV13.V0903ClockPhysicalAxes
import ColdStartV13.V0903TimeJointDomain
import ColdStartV13.V0903TimeUnitEndpoint

/-! Both precision transfers, evaluated on any representation of the
*same* actual native old law and incoming Haar density. Their selected
likelihoods may differ between lemmas, but uniqueness here identifies the
actual densities before defining any score or conditional expectation. -/
namespace ColdStartV13.V0903QuantitativeOriginalRootLengths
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
open GibbsCurvature (gibbs scaledPotential)
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open RelativeDeBruijn (densityLaw)
open VisitLengthDensity (lo hi law)
open VisitLengthEnds (cutoffConstant tailConstant)
open V0903QuantitativeTerminalMeans (full low coincide)
open V0903QuantitativeNativeLength (cost)
open V0903QuantitativeNativeNoisyLength (gap)
open scoped ENNReal ContDiff
noncomputable section

theorem actual : ∃ Amin B₀:ℕ,∀{d:ℕ}(D:Data d),Amin≤D.A→0<d→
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
    ∀ (E:B D.p h d≃B D.p h d),
    ⇑(native E)=chartMap D.frame 0 0→ContDiff ℝ 3 (native E)→ContDiff ℝ 3 (native E).symm→
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ),
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let μ:=fun s=>(fill Λ (c s)).map (native E)
    let ℓ:=law d step
    ∀(P:Joint X→ℝ)(f:ℝ→State d (M D.p h)→ℝ),
      (Λ.map (WithLp.toLp 2)=densityLaw volume P ∧ ContDiff ℝ 2 P ∧ ∀z,0<P z)→
      (∀s∈Ioo lo hi,μ s=densityLaw (vol d (M D.p h)) (f s) ∧
          VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s))→
      (∀s∈Ioo lo hi,ExponentialSquareMoment.HasMoment (μ s) ∧
          VisitPostChartFourthTransport.fourth (μ s) (f s)≠⊤)→
      let I:=ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
      let K:=Kex Λ ν
      let e:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+K.toReal))
      let bill:=4*((((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
        ENNReal.ofReal D.a*budget D step Λ ν I)+I)
      let cap:=4*(ENNReal.ofReal (D.q⁻¹^577)*(1+K)+I)
      let b:=|exp 2+2*((2*(4*VisitGeneralMixedNormalize.price B₀ D.L (1/8) (1/2))*exp 3)*(exp 2+1))|
      let Bk:=ENNReal.ofReal (5*D.a*VisitCoefficientPrecisionCeiling.cap D)*Data.excess Λ ν
      let k:=ENNReal.ofReal (cutoffConstant D.L)
      let z:=ENNReal.ofReal (tailConstant D.L)
      let a:=V0903QuantitativeLengthOmegaPaid.factor D.L
      let A:=fun s=>full D.L (μ s) (f s) J₁ (η s)
      let B':=fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun p=>1/p)
      let C:=fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun _=>0)
      (∫⁻s,ENNReal.ofReal |A s-B' s| ∂ℓ)≤k*(a*(bill+e))+z*((a*(cap+e))*ENNReal.ofReal hi) ∧
      ∀r:ℝ,0<r→(∫⁻s,ENNReal.ofReal |B' s-C s| ∂ℓ)≤
        ENNReal.ofReal (b+8*r*b^2)*(k*(bill+e)+z*((cap+e)*ENNReal.ofReal hi))+
        ENNReal.ofReal ((32*r)⁻¹)*(k*(4*D.maximum step Λ)+z*(Bk*ENNReal.ofReal hi)+e):=by
  obtain ⟨m₁,L₁⟩:=V0903QuantitativeNativeLength.actual
  obtain ⟨m₂,B₀,L₂⟩:=V0903QuantitativeNativeNoisyLength.actual
  refine ⟨max m₁ m₂,B₀,?_⟩
  intro d D hA hd X h ξ prior ν J₀ J₁ η c i E ec dc ci hist step Λ _ μ ℓ P f lP src four
    I K e bill cap b Bk k z a A B' C
  obtain ⟨H,S₁,C₁,_,ec₁,one⟩:=L₁ D ((le_max_left _ _).trans hA) hd
  obtain ⟨_,S₂,C₂,_,ec₂,two⟩:=L₂ D ((le_max_right _ _).trans hA) hd
  have e₁:C₁=native E:=Equiv.ext fun x=>congrFun ((ec₁ 0 0).trans ec.symm) x
  have e₂:C₂=native E:=Equiv.ext fun x=>congrFun ((ec₂ 0 0).trans ec.symm) x
  rw [e₁] at one
  rw [e₂] at two
  let ζ:Reduction D.p D.H:=H.symm ▸ unit D.p h
  let ζ':Reduction D.p (h+1):=H ▸ ζ
  have undo {x y:ℕ}(t:x=y)(q:Reduction D.p y):
      (t ▸ (show Reduction D.p x from t.symm ▸ q):Reduction D.p y)=q:=by cases t;rfl
  have uζ:ζ'=unit D.p h:=undo H (unit D.p h)
  let v:=V0903ClockPhysicalAxes.billVector ζ'
  have hv:∀ s∈Icc (0:ℝ) (1/16),∀p:ℝ,10≤p→∑j,(v j)^2≤4:=
    fun _ _ _ _=>(V0903ClockPhysicalAxes.bill_mass D.p1 ζ').trans (by norm_num)
  obtain ⟨P₁,k₁,lP₁,_,one⟩:=one hist step
  obtain ⟨P₂,k₂,lP₂,_,two⟩:=two hist step
  have eP₁:P₁=P:=VisitTerminalSameDensityTame.same volume _ _ lP₁.2.1.continuous lP.2.1.continuous
    (fun x=>(lP₁.2.2 x).le) (fun x=>(lP.2.2 x).le) (lP₁.1.symm.trans lP.1)
  have eP₂:P₂=P:=VisitTerminalSameDensityTame.same volume _ _ lP₂.2.1.continuous lP.2.1.continuous
    (fun x=>(lP₂.2.2 x).le) (fun x=>(lP.2.2 x).le) (lP₂.1.symm.trans lP.1)
  subst P₁;subst P₂
  obtain ⟨q₁,c₁,p₁,s₁,H₁⟩:=one ζ (fun _ _=>v) hv
  obtain ⟨q₂,c₂,p₂,s₂,H₂⟩:=two ζ (fun _ _=>v) hv
  dsimp only at s₁ s₂ H₁ H₂
  simp only [show (H ▸ ζ:Reduction D.p (h+1))=unit D.p h from uζ] at s₁ s₂ H₁ H₂
  have hL:1≤(D.L:ℝ):=by exact_mod_cast D.pars.2.2
  have hs(s:ℝ)(t:s∈Ioo lo hi):s∈Icc (0:ℝ) (1/16):=
    ⟨by linarith only [show (1/32:ℝ)<s from t.1],t.2.le⟩
  have hpos(s:ℝ)(t:s∈Ioo lo hi):∀x,0<f s x:=(VisitTerminalBetaTameLogGradient.actual _ (src s t).2.1).1
  have eq₁(s:ℝ)(t:s∈Ioo lo hi):obs (native E) (raw q₁ (c s))=f s:=
    coincide _ dc ci q₁ c₁ p₁ (c s) (f s) (src s t).2.2.1.continuous (hpos s t)
      ((s₁ s (hs s t)).symm.trans (src s t).1)
  have eq₂(s:ℝ)(t:s∈Ioo lo hi):obs (native E) (raw q₂ (c s))=f s:=
    coincide _ dc ci q₂ c₂ p₂ (c s) (f s) (src s t).2.2.1.continuous (hpos s t)
      ((s₂ s (hs s t)).symm.trans (src s t).1)
  have supp:∀ᵐs ∂ℓ,s∈Ioo lo hi:=V0903TimeJointDomain.length_support d step
  constructor
  · apply (lintegral_mono_ae (supp.mono fun s t=>?_)).trans ((le_self_add).trans (H₁ i))
    change ENNReal.ofReal |A s-B' s|≤cost D.L (μ s) (obs (native E) (raw q₁ (c s))) J₁ (η s) i
    rw [eq₁ s t];exact (V0903QuantitativeNativePriceMeans.first hL (μ s) (f s) J₁ (η s) i).le
  · intro r hr
    apply (lintegral_mono_ae (supp.mono fun s t=>?_)).trans (H₂ r hr)
    change ENNReal.ofReal |B' s-C s|≤gap D.L (μ s) (obs (native E) (raw q₂ (c s))) J₁ (η s) i
    rw [eq₂ s t]
    let :IsProbabilityMeasure (μ s):=(src s t).2.2.2
    obtain ⟨_,_,_,_,_,lj,_,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode
      (r:=sqrt (1-(1/2:ℝ)^2)) (by norm_num) (Real.sqrt_le_one.mpr (by norm_num))
    exact V0903QuantitativeNativePriceMeans.second hL (μ s) (four s t).1 (f s) (src s t).2.2.1
      (hpos s t) (four s t).2 J₁ lj (η s) i
end
end ColdStartV13.V0903QuantitativeOriginalRootLengths
#assert_standard_axioms ColdStartV13.V0903QuantitativeOriginalRootLengths.actual
