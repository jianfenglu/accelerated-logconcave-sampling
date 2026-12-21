import ColdStartV13.V0903QuantitativeZeroPair
import ColdStartV13.V0903TimeAnalyticRead
import ColdStartV13.VisitTerminalOriginalTargetReference

/-! The unsheared normalized clock pairing at a literal supported time
uses the identical signed zero-row functional as the original precision
interpolation. All score L², source positivity and mass bounds are obtained
from the true retained source; no quantitative original score estimate is
used to identify the two pairings. -/
namespace ColdStartV13.V0903QuantitativeZeroSample
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open VisitNativeAncestralDensity (State vol)
open VisitArrayConditioning (Space)
open VisitTerminalFullArrayPack (pack native)
open VisitStackAuxiliaryFullLabels (M slot)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitTerminalAllNodeTape (N B)
open VisitNativeTraceRead (peek)
open VisitTerminalRealizeInput (draw)
open VisitTerminalAllVisitChart (zeroGain)
open VisitLocalActualRayEnvelope (actualLocalReadout)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitSubarrayCoordinates (spareCompletion)
open ScheduledComparisonLaw (phaseLaw)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeOriginalFamily (fill)
open VisitTerminalRankLift (gain)
open V0903TimeScoreCoordinates (mark Domain)
open V0903TimeProjectedSign (yinj oinj)
open V0903TimePhysicalKL (fullRead)
open VisitTerminalPaddedFrame (act ldir)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalCalibratedDirect (lo)
open GibbsCurvature (scaledPotential gibbs)
open GaussianConvolution (smoothedPotential)
open VisitComplementDensity (pairDensity)
open V0903QuantitativeSignedRead (signed)
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "A" => (X×X)×X

set_option maxHeartbeats 1800000 in
theorem actual (D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p ((D.H-1)+1))
    (E:B D.p (D.H-1) d≃B D.p (D.H-1) d)
    (row:∀x,let z:=draw 0 0 (pack D.p (D.H-1) d x)
      (native E x).1=VisitContinuousReadoutGrowth.rootReadout D.frame 0 0 1 z ∧
      (native E x).1=x.1+(1/2:ℝ) • peek (slot none) (native E x) ∧
      ∀w:N D.p (D.H-1),(peek (slot (some (.inl w))) (native E x),peek (slot (some (.inr w))) (native E x))=
        actualLocalReadout D.frame 0 0 w.val zeroGain z)
    {s:ℝ}(hs:s∈Ico (1/32:ℝ) (1/16)){p:ℝ}(hp:10≤p)
    (f:State d (M D.p (D.H-1))→ℝ)(cf:ContDiff ℝ 2 f)(tf:VisitFiniteGaussianProjection.TameRatio f 1)
    (i:Fin (VisitActualTraceSlots.physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))(F:A→ℝ):
    let h:=D.H-1
    let m:=VisitActualTraceSlots.physicalCount D.p h+Wn D.p h
    let η:=physicalCoeffs ζ s
    let Λ:=phaseLaw D.frame h (Precision.ξ D.A D.k D.κ) hist (step+1)
    let μ:=(fill Λ (spareCompletion η)).map (native E)
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let β:=gain p
    let T:=fullRead (d:=d) η i β
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let J:=smoothedPotential prior r
    let a:=HeatEquation.density prior (r^2)
    let g:=pairDensity (E:=X) (pairDensity (E:=X) a)
    let ν:=((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)
    let u:=mark (logRatio F g) yinj
    let w:=mark (logRatio F g) oinj
    let Y:=fun z:State d (m+1)=>z.1
    let body:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    μ=densityLaw (vol d (m+1)) f →IsProbabilityMeasure μ →
    P.map T=densityLaw ν F → Domain («X»:=X) ν F g →
    (∫z,inner ℝ (u (T z)) (w (T z)) ∂P)/β=
      signed P (lo Y body x η i 0 p) (fun t=>position f J t.1.1)
        (fun t=>momentum f (ldir η) t.1.1+(1+(0:ℝ)) • momentum f (act η-ldir η) t.1.1):=by
  intro h m η Λ μ γ P β T prior r J a g ν u w Y body x law hμ read dom
  let := hμ
  have pf:= (VisitTerminalBetaTameLogGradient.actual f tf).1
  obtain ⟨mom,h₄,_,_⟩:=V0903TimeAnalyticRead.original D hist step ζ E row hs f cf.continuous pf law
  have hr:0<r:=by dsimp only [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨cj,ea,_,_,_,lj,_,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have er:∀x,a x=exp (-J x):=fun x=>(ea x).symm
  have ca:ContDiff ℝ 2 a:=by rw [funext er];exact (cj.neg.exp).of_le (by norm_num)
  obtain ⟨M₂,_,_,_,iU⟩:=VisitTerminalOriginalPhaseVectors.actual μ mom f cf pf h₄ J lj
  have s₀:0≤s:=by linarith only [hs.1]
  have mass:∑j,(η j)^2≤1/128:=(VisitStackAuxiliaryColumnIdentity.physical_mass ζ s).trans_le
    ((VisitCoefficientPhysicalPath.retained_mass D.p1 ζ s).trans (by nlinarith [mul_nonneg s₀ (sub_nonneg.mpr hs.2.le)]))
  have c:=V0903QuantitativeZeroPair.actual μ f law cf pf tf η i mass hp F J a (cj.differentiable (by norm_num))
    ca lj er (iU.mono_exponent (by norm_num)) (fun e=>(M₂ e).2.mono_exponent (by norm_num)) read dom
  have ez :
      ((fun t:(State d (m+1)×X)×X=>momentum f (ldir η) t.1.1)+
        (fun t=>momentum f (act η-ldir η) t.1.1)) =
      (fun t=>momentum f (ldir η) t.1.1+(1+(0:ℝ)) • momentum f (act η-ldir η) t.1.1) := by
    funext t
    simp only [Pi.add_apply,add_zero,one_smul]
  rw [ez] at c
  dsimp only [P,γ,β,T,u,w,g,Y,body,x]
  exact c
end
end ColdStartV13.V0903QuantitativeZeroSample
#assert_standard_axioms ColdStartV13.V0903QuantitativeZeroSample.actual
