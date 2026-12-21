import ColdStartV13.V0106SeedPrior
import ColdStartV13.V0903QuantitativeKeptHistory
import ColdStartV13.V0903QuantitativeEndpointTape
import ColdStartV13.V0903QuantitativeRefresh

/-! The bracket integral of the signed sheared clock endpoint is literally
the `before` object already used by the audited OU refresh tariff. A common
fixed incoming history suffices at every fresh scalar in the length support.
The density and Domain assumptions are exactly the two analytic read
outputs of TimeDataSign; no pairing equality or budget is assumed. -/
namespace ColdStartV13.V0903QuantitativePostBracket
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
noncomputable section
variable {d:ℕ}[Nontrivial (Space d)]
local notation "X" => Space d
local notation "S" => X×X

set_option maxHeartbeats 900000 in
omit [Nontrivial (Space d)] in
theorem actual (D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)
    (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀g₁ g₂ x,let z:=draw g₁ g₂ (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain z)
    {s:ℝ}(hs:s∈Ico (1/32:ℝ) (1/16))(F:ℝ→S→ℝ):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let j:=step+1
    let η:=physicalCoeffs (unit D.p h)
    let i:=rootRow D.p h
    let Λ:=phaseLaw D.frame h ξ hist j
    let μ:=fun t=>(fill Λ (spareCompletion (η t))).map (native E)
    let γ:=stdGaussian X
    let Z:=((μ s).prod γ).prod γ
    let T:=fun p=>keptRead (d:=d) (η s) i (gain p)
    let prior:=gibbs (scaledPotential D.U D.a)
    let g:=pairDensity (E:=X) (HeatEquation.density prior 1)
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let u:=fun p=>mark (logRatio (F p) g) (inl ℝ X X)
    let w:=fun p=>mark (logRatio (F p) g) (inr ℝ X X)
    (∀p,10≤p→Z.map (T p)=densityLaw ν (F p) ∧ Domain («X»:=X) ν (F p) g) →
    (∫p,(∫z,inner ℝ (u p (T p z)) (w p (T p z)) ∂Z)/gain p ∂bracketMeasure D.L)=
       V0903QuantitativeRefresh.before D h ξ j (pastLengths j hist,s):=by
  intro h ξ j η i Λ μ γ Z T prior g ν u w read
  let Q:=preNoiseKernel D.frame h ξ j (pastLengths j hist,s)
  let :IsProbabilityMeasure Q:=(preNoiseKernel_markov D.frame h ξ j).isProbabilityMeasure _
  let :IsProbabilityMeasure prior:=V0106NativeSourceEntropy.prior_probability D
  let V:=smoothedPotential prior 1
  have e:ModerateInitializationEntropy.J (scaledPotential D.U D.a)=V:=by
    funext x
    change -log (HeatEquation.density prior 1 x)=V x
    rw [V0903QuantitativeEndpointDensity.heat prior,log_exp,neg_neg]
  have dv:Differentiable ℝ V:=(GaussianConvolution.smoothedPotential_contDiff prior (by norm_num:0<(1:ℝ))).differentiable (by norm_num)
  have hb:0<s/2:=by linarith only [hs.1]
  have support:∀ᵐp ∂bracketMeasure D.L,p∈Ioc (10:ℝ) (endPoint D.L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  unfold V0903QuantitativeRefresh.before
  rw [e]
  apply integral_congr_ae
  filter_upwards [support] with p hp
  obtain ⟨law,dom⟩:=read p hp.1.le
  apply V0903QuantitativeEndpointTape.actual Z (T p) (T p).continuous.measurable Q hb hp.1.le prior (F p) dv _ law dom
  have mt:Z.map (T p)=kept μ η i (gain p) s:=by
    change Z.map (⇑(keptRead (d:=d) (η s) i (gain p)))=_
    unfold kept
    apply Measure.map_congr
    exact ae_of_all _ (keptRead_apply (η s) i (gain p))
  exact mt.trans (V0903QuantitativeKeptHistory.actual D hist step E row hs (gain p))
end
end ColdStartV13.V0903QuantitativePostBracket
#assert_standard_axioms ColdStartV13.V0903QuantitativePostBracket.actual
