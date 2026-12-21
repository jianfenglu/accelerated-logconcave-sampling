import ColdStartV13.V0903QuantitativeNativeLength
import ColdStartV13.V0903QuantitativeNativeNoisyLength
import ColdStartV13.V0903QuantitativeTerminalMeans
import ColdStartV13.V0903QuantitativeSignedIntegrable

/-! The original positive native density controls both absolute precision
gaps between the three signed bracket means. In particular Jensen here is
for the genuine lower noisy score and does not posit integrable versions
of an arbitrary conditional pairing. -/
namespace ColdStartV13.V0903QuantitativeNativePriceMeans
open Real MeasureTheory ProbabilityTheory Set
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek)
open VisitTerminalOriginalPhaseVectors (position momentum)
open VisitTerminalPaddedFrame (ldir act)
open VisitTerminalCalibratedDirect (hi lo)
open V0903QuantitativeTerminalMeans (full low)
open V0903QuantitativeSignedRead (signed)
open V0903QuantitativeNativeLength (cost)
open V0903QuantitativeNativeNoisyLength (gap)
open VisitTerminalBracketEndpointBudget (bracket_eq)
open VisitPrecisionAverage (average)
open OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)

theorem first {L:ℝ}(hL:1≤L)(μ:Measure S)(f:S→ℝ)(J:X→ℝ)(η:Fin m→ℝ)(i:Fin m):
    ENNReal.ofReal |full L μ f J η-low L μ f J η i (fun p=>1/p)|=cost L μ f J η i:=by
  unfold full low cost
  simp only [bracket_eq hL]

theorem second {L:ℝ}(hL:1≤L)(μ:Measure S)[IsProbabilityMeasure μ]
    (hm:ExponentialSquareMoment.HasMoment μ)(f:S→ℝ)(cf:ContDiff ℝ 2 f)(pf:∀z,0<f z)
    (h₄:VisitPostChartFourthTransport.fourth μ f≠⊤)(J:X→ℝ){K:NNReal}(lJ:LipschitzWith K (gradient J))
    (η:Fin m→ℝ)(i:Fin m):
    ENNReal.ofReal |low L μ f J η i (fun p=>1/p)-low L μ f J η i (fun _=>0)|≤gap L μ f J η i:=by
  let Y:=fun z:S=>z.1
  let R:=fun z:S=>fun j:Fin m=>peek j.castSucc z
  let x:=peek (d:=d) (Fin.last m)
  let U:=position f J
  let V:=momentum f (ldir η)
  let F:=momentum f (act η-ldir η)
  let γ:=stdGaussian X
  let Q:=(μ.prod γ).prod γ
  let B:=fun h p=>signed Q (lo Y R x η i h p) (fun z=>U z.1.1) (fun z=>V z.1.1+(1+h) • F z.1.1)
  obtain ⟨hM,_,_,cU,iU⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f cf pf h₄ J lJ
  obtain ⟨_,iA,iB⟩:=V0903QuantitativeSignedIntegrable.actual hL μ Y R x U V F measurable_fst
    (Measurable.of_eval fun j:Fin m=>(peek j.castSucc).continuous.measurable) x.continuous.measurable
    cU.measurable (hM _).1.measurable (hM _).1.measurable (iU.mono_exponent (by norm_num))
    ((hM _).2.mono_exponent (by norm_num)) ((hM _).2.mono_exponent (by norm_num)) η i
  change ENNReal.ofReal |(∫p,B (1/p) p ∂bracketMeasure L)-(∫p,B 0 p ∂bracketMeasure L)|≤
    ENNReal.ofReal (average L (fun p=>|B (1/p) p-B 0 p|))
  rw [←bracket_eq hL,←integral_sub iA iB]
  exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
end
end ColdStartV13.V0903QuantitativeNativePriceMeans
#assert_standard_axioms ColdStartV13.V0903QuantitativeNativePriceMeans.first
#assert_standard_axioms ColdStartV13.V0903QuantitativeNativePriceMeans.second
