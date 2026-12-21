import ColdStartV13.V0903QuantitativePostBracket
import ColdStartV13.V0903QuantitativeZeroSample
import ColdStartV13.V0903QuantitativeTerminalMeans
import ColdStartV13.V0903QuantitativeSignedIntegrable
import ColdStartV13.V0903TimeJointDomain

/-! The one-sided signed clock estimate on the actual all-one root becomes
exactly the C₀ minus physical pre-refresh gap on the original fresh length
law. Integrability of the two bracket terms is justified before splitting. -/
namespace ColdStartV13.V0903QuantitativeTimeToPhysical
open MeasureTheory ProbabilityTheory Real Set ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitStackAuxiliaryFullLabels (slot)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalAllNodeTape (N B)
open VisitTerminalFullArrayPack (native pack)
open VisitNativeTraceRead (peek)
open VisitTerminalRealizeInput (draw)
open VisitTerminalAllVisitChart (zeroGain)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open ClockScheduledHstarPrice (Data)
open V0903TimeOriginalFamily (fill)
open V0903TimePhysicalKL (keptRead keptRead_apply kept)
open V0903TimeUnitEndpoint (unit)
open V0903PhysicalNextLaw (rootRow)
open VisitTerminalRankLift (gain)
open ScheduledComparisonLaw (phaseLaw)
open RandomLengthDisintegration (pastLengths)
open ComparisonEndpointKernels (preNoiseKernel preNoiseKernel_markov)
open V0903TimeScoreCoordinates (mark Domain)
open RelativeDeBruijn (logRatio densityLaw)
open VisitComplementDensity (pairDensity)
open GaussianConvolution (smoothedPotential)
open GibbsCurvature (scaledPotential gibbs)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open VisitNativeAncestralDensity (State vol)
open V0903TimePhysicalKL (fullRead)
open VisitTerminalPaddedFrame (act ldir)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalCalibratedDirect (lo)
open V0903QuantitativeSignedRead (signed)
open V0903TimeProjectedSign (yinj oinj)
open VisitLengthDensity (law)
open scoped ENNReal MeasureTheory ContDiff
noncomputable section
variable {d:ℕ}[Nontrivial (Space d)]
local notation "X" => Space d
local notation "A₀" => (X×X)×X
local notation "A₁" => X×X
omit [Nontrivial (Space d)] in
set_option maxHeartbeats 900000 in
theorem actual (D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)
    (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀g₁ g₂ x,let z:=draw g₁ g₂ (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain z)
    (f:ℝ→State d (VisitStackAuxiliaryFullLabels.M D.p (D.H-1))→ℝ)(F:ℝ→ℝ→A₀→ℝ)(F':ℝ→ℝ→A₁→ℝ):
    let n:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let I:=Ioo (1/32:ℝ) (1/16)
    let η:=physicalCoeffs (unit D.p n)
    let i:=rootRow D.p n
    let m:=VisitActualTraceSlots.physicalCount D.p n+VisitStackAuxiliaryFullLabels.size D.p n
    let Λ:=phaseLaw D.frame n ξ hist (step+1)
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
    let γ:=stdGaussian X
    let Z:=fun s=>((μ s).prod γ).prod γ
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=Real.sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    let g:=pairDensity (E:=X) (pairDensity (E:=X) (HeatEquation.density prior (r^2)))
    let q:=pairDensity (E:=X) (HeatEquation.density prior 1)
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let τ:=ν.prod (volume:Measure X)
    let T:=fun s p=>fullRead (d:=d) (η s) i (gain p)
    let T':=fun s p=>keptRead (d:=d) (η s) i (gain p)
    let pLaw:=bracketMeasure D.L
    let ℓ:=law d step
    let pre:=fun s p=>(∫w,inner ℝ (mark (logRatio (F s p) g) yinj (T s p w))
      (mark (logRatio (F s p) g) oinj (T s p w)) ∂Z s)/gain p
    let post:=fun s p=>(∫w,inner ℝ (mark (logRatio (F' s p) q) (inl ℝ X X) (T' s p w))
      (mark (logRatio (F' s p) q) (inr ℝ X X) (T' s p w)) ∂Z s)/gain p
    let C₀:=fun s=>V0903QuantitativeTerminalMeans.low D.L (μ s) (f s) J (η s) i (fun _=>0)
    let P:=fun s=>V0903QuantitativeRefresh.before D n ξ (step+1) (pastLengths (step+1) hist,s)
    (∀s∈I,μ s=densityLaw (vol d (m+1)) (f s) ∧
      VisitFiniteGaussianProjection.TameRatio (f s) 1 ∧ ContDiff ℝ 2 (f s) ∧ IsProbabilityMeasure (μ s)) →
    (∀s∈I,∀p,10≤p→ ((Z s).map (T s p)=densityLaw τ (F s p) ∧ Domain («X»:=X) τ (F s p) g) ∧
      ((Z s).map (T' s p)=densityLaw ν (F' s p) ∧ Domain («X»:=X) ν (F' s p) q)) →
    (∀s∈I,Integrable (fun p=>pre s p-post s p) pLaw) →
    Integrable (fun z:ℝ×ℝ=>pre z.1 z.2-post z.1 z.2) (ℓ.prod pLaw) →
      Integrable (C₀-P) ℓ ∧
      (∫s,(C₀ s-P s) ∂ℓ)=∫s,∫p,pre s p-post s p ∂pLaw ∂ℓ:=by
  intro n ξ I η i m Λ μ γ Z prior r J g q ν τ T T' pLaw ℓ pre post C₀ P src reads diff joint
  let Y:=fun z:State d (m+1)=>z.1
  let body:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
  let x:=peek (d:=d) (Fin.last m)
  let U:=fun s=>position (f s) J
  let V:=fun s=>momentum (f s) (ldir (η s))
  let K:=fun s=>momentum (f s) (act (η s)-ldir (η s))
  let low:=fun s p=>signed (Z s) (lo Y body x (η s) i 0 p)
    (fun w=>U s w.1.1) (fun w=>V s w.1.1+(1+(0:ℝ)) • K s w.1.1)
  have sp:∀ᵐp ∂pLaw,10≤p:=(V0903TimeJointDomain.precision_support D.L).mono (fun _ hp=>hp.1.le)
  have e:∀ᵐs ∂ℓ,(∫p,pre s p-post s p ∂pLaw)=(C₀-P) s:=by
    filter_upwards [V0903TimeJointDomain.length_support d step] with s hs
    let hs':s∈Ico (1/32:ℝ) (1/16):=⟨hs.1.le,hs.2⟩
    obtain ⟨srcL,tf,cf,hμ⟩:=src s hs
    let :IsProbabilityMeasure (μ s):=hμ
    have ep:pre s=ᵐ[pLaw] low s:=sp.mono fun p hp=>
      V0903QuantitativeZeroSample.actual D hist step (unit D.p n) E (row 0 0) hs' hp (f s) cf tf i (F s p)
        srcL hμ (reads s hs p hp).1.1 (reads s hs p hp).1.2
    have pf:∀z,0<f s z:=(VisitTerminalBetaTameLogGradient.actual (f s) tf).1
    obtain ⟨mom,h₄,_,_⟩:=V0903TimeAnalyticRead.original D hist step (unit D.p n) E (row 0 0) hs' (f s) cf.continuous pf srcL
    have hr:0<r:=by dsimp only [r];norm_num
    have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
    obtain ⟨_,_,_,_,_,lj,_,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
    obtain ⟨M₂,_,_,cU,iU⟩:=VisitTerminalOriginalPhaseVectors.actual (μ s) mom (f s) cf pf h₄ J lj
    have ib:Integrable (low s) pLaw:=(V0903QuantitativeSignedIntegrable.actual (by exact_mod_cast D.pars.2.2 : 1≤(D.L:ℝ))
      (μ s) Y body x (U s) (V s) (K s) measurable_fst (Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable))
      x.continuous.measurable cU.measurable (M₂ _).1.measurable (M₂ _).1.measurable
      (iU.mono_exponent (by norm_num)) ((M₂ _).2.mono_exponent (by norm_num)) ((M₂ _).2.mono_exponent (by norm_num)) (η s) i).2.2
    have ja:Integrable (pre s) pLaw:=ib.congr ep.symm
    have jb:Integrable (post s) pLaw:=(ja.sub (diff s hs)).congr (ae_of_all _ fun p=>by change pre s p-(pre s p-post s p)=_;ring)
    have epost:(∫p,post s p ∂pLaw)=P s:=V0903QuantitativePostBracket.actual D hist step E row hs' (F' s)
      (fun p hp=>(reads s hs p hp).2)
    rw [integral_sub ja jb,integral_congr_ae ep,epost];rfl
  let : IsProbabilityMeasure pLaw :=
    VisitBracketProbability.bracket_probability (by exact_mod_cast D.pars.2.2 : 1 ≤ (D.L : ℝ))
  exact ⟨joint.integral_prod_left.congr e,(integral_congr_ae e).symm⟩
end
end ColdStartV13.V0903QuantitativeTimeToPhysical
#assert_standard_axioms ColdStartV13.V0903QuantitativeTimeToPhysical.actual
