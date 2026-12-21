import ColdStartV13.VisitTerminalCombinedRoughCap
import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalOriginalCapDyadic
namespace ColdStartV13.VisitTerminalActualCombinedCap
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff ProbabilityTheory Gradient MeasureTheory
noncomputable section
set_option maxHeartbeats 850000

/-- Literal original upper observation, same old unattenuated law and same
three conditional marks as the endpoint inequality. Corrections are
tested on the original upper function `hi`; not all possible observations
and not a uniform-in-N estimate. -/
theorem actual {m d A K s j:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑k,(η k)^2≤1/128)
    (J:Space d→ℝ)(hJ:ContDiff ℝ 4 J)(jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    {K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J)){a₀:ℝ}(na:0≤a₀)(ha₀:a₀≤1)
    (hK:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt a₀)
    (hd:K=2^s)(hA:90≤A)(hcut:A^2≤K)(hL:1≤Precision.bits A K s)(hj:j+2≤38000)
    {p I k:ℝ}(hp:p∈Icc 10 (endPoint (Precision.bits A K s)+4))(hI:0≤I)(hk:0≤k):
    let X:=Space d
    let ν:=μ.prod (stdGaussian X)
    let y:=fun z:State d (m+1)=>z.1
    let rows₀:=fun z:State d (m+1)=>fun k:Fin m=>peek k.castSucc z
    let S₁:=fun z:State d (m+1)=>peek (Fin.last m) z
    let O:=hi y rows₀ S₁ η p
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let Hess:=hessianRoot J (hJ.of_le (by norm_num))
    let HZ:=VisitTerminalTrueCurvaturePrice.marked y Hess Z₀
    let upper:=ColdStartV13.VisitTerminalTrueCurvaturePrice.upper μ y rows₀ S₁
    ∀(u δ h z:((X×(Fin m→X))×X)→X),
    MemLp (u ∘ O) 2 ν → MemLp (δ ∘ O) 2 ν → MemLp (h ∘ O) 2 ν →
    ν[(U ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (fun t=>u (O t)+δ (O t)) →
    ν[(F₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
      (fun t=>h (O t)-((1/2:ℝ)*η i) • (u (O t)+δ (O t))) →
    ν[(Z₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (z ∘ O) →
    rms ν (u ∘ O)≤I →
    rms ν (δ ∘ O)+rms ν (h ∘ O)≤(Precision.q A K)⁻¹^j*(1+I+k) →
    rms ν (z ∘ O)≤3*p*k →
    upper U η p+upper F₀ η p+2*upper HZ η p+3*a₀*upper F₀ η p+
       (2:ℝ)^(-4*(Precision.bits A K s:ℝ))≤(2:ℝ)^(20*(Precision.bits A K s:ℝ))*(1+I+k):=by
  intro X ν y rows₀ S₁ O U Z₀ F₀ Hess HZ upper u δ h z iu id ih eU eF eZ bu bH bz
  let a:ℝ:=(1/2:ℝ)*η i
  have ha:|a|≤1:=by
    have he:(η i)^2≤1/128:=(Finset.single_le_sum (fun k _=>sq_nonneg (η k)) (Finset.mem_univ i)).trans hη
    have ea:|η i|^2=(η i)^2:=sq_abs _
    dsimp only [a];rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    nlinarith only [he,ea,sq_nonneg (|η i|-1)]
  let T:=fun z:((X×(Fin m→X))×X)=>Hess z.1.1
  have mY:Measurable y:=measurable_fst
  have mR:Measurable rows₀:=Measurable.of_eval fun k=>(peek k.castSucc).continuous.measurable
  have mS:Measurable S₁:=(peek (Fin.last m)).continuous.measurable
  have mO:Measurable O:=(measurable_hi y mY rows₀ mR S₁ mS η).comp (measurable_const.prodMk measurable_id)
  have mT:StronglyMeasurable T:=
    ((hessianRoot_continuous J (hJ.of_le (by norm_num)) jPSD).comp (continuous_fst.comp continuous_fst)).stronglyMeasurable
  obtain ⟨hZ,_,_,_,_⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have mZ:Measurable Z₀:=(hZ (ldir η)).1.measurable
  have iZ:MemLp Z₀ 2 μ:=(hZ (ldir η)).2.mono_exponent (by norm_num)
  have b:=VisitTerminalCombinedRoughCap.same_law ν O mO T mT na ha₀ (fun z=>hK z.1.1) ha
    (U ∘ Prod.fst) (F₀ ∘ Prod.fst) (Z₀ ∘ Prod.fst) (mZ.comp measurable_fst) (iZ.comp_fst _)
    (u ∘ O) (δ ∘ O) (h ∘ O) (z ∘ O) iu id ih eU eF eZ
  have bs:upper U η p+upper F₀ η p+2*upper HZ η p+3*a₀*upper F₀ η p
      ≤18*(I+(rms ν (δ ∘ O)+rms ν (h ∘ O))+3*p*k):=by
    change upper U η p+upper F₀ η p+2*upper HZ η p+3*a₀*upper F₀ η p
      ≤18*(rms ν (u ∘ O)+rms ν (δ ∘ O)+rms ν (h ∘ O)+rms ν (z ∘ O)) at b
    linarith only [b,bu,bz]
  exact VisitTerminalOriginalCapDyadic.actual hd hA hcut hL hj hp hI hk bH bs
end
end ColdStartV13.VisitTerminalActualCombinedCap
#print axioms ColdStartV13.VisitTerminalActualCombinedCap.actual
