import ColdStartV13.VisitTerminalRoughNativeCapFromRows
import ColdStartV13.VisitTerminalRoughRowBank

namespace ColdStartV13.VisitTerminalRoughActualViewsCap
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum position)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff ProbabilityTheory Gradient MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
variable {m d:ℕ}
local notation "X" => Space d
local notation "ObsBlock" => ((X×(Fin m→X))×X)

/-- The same-clock root and local physical views pay the exact crude upper cap.
The root and local shapes are kept distinct in the finite sum. -/
theorem actual (C:Data d) (μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑k,(η k)^2≤1/128)
    (J:X→ℝ)(hJ:ContDiff ℝ 4 J)(jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    {K₀:NNReal}(hJK:LipschitzWith K₀ (gradient J))
    (hsqrt:∀y,‖hessianRoot J (hJ.of_le (by norm_num)) y‖≤sqrt C.a)
    {p I K:ℝ}(hp:p∈Icc 10 (endPoint C.L+4))(hI:0≤I)(hK:0≤K) :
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
    let Ix:=N C.p (C.H-1)
    ∀(u δ h z:ObsBlock→X)(r:ObsBlock→V (Bool×Fin d))(l:ObsBlock→Ix→V (Option Bool×Fin d)),
    MemLp (u ∘ O) 2 ν → AEStronglyMeasurable (δ ∘ O) ν →
    AEStronglyMeasurable (h ∘ O) ν →
    Measurable r → (∀i,Measurable (fun t=>l t i)) →
    ν[(U ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (fun t=>u (O t)+δ (O t)) →
    ν[(F₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν]
      (fun t=>h (O t)-((1/2:ℝ)*η i) • (u (O t)+δ (O t))) →
    ν[(Z₀ ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (z ∘ O) →
    rms ν (u ∘ O)≤I → rms ν (z ∘ O)≤3*p*K →
    (∀ᵐ t ∂ν,‖δ (O t)‖^2+‖h (O t)‖^2≤(C.q⁻¹)^23*(‖r (O t)‖^2 + ∑ i,‖l (O t) i‖^2)) →
    ((∫⁻ t,ENNReal.ofReal (‖r (O t)‖^2) ∂ν)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K)) →
    (∀ j,(∫⁻ t,ENNReal.ofReal (‖l (O t) j‖^2) ∂ν)≤ENNReal.ofReal (2+4*(C.q⁻¹)^110*K)) →
    upper U η p+upper F₀ η p+2*upper HZ η p+3*C.a*upper F₀ η p+
      (2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*(1+I+K) := by
  intro ν y rows₀ S₁ O U Z₀ F₀ Hess HZ upper Ix u δ h z r l iu mδ mh mr ml eU eF eZ bu bz geom br bl
  let M:=VisitTerminalRoughRowBank.ofViews r l
  have mO:Measurable O :=
    (measurable_hi y measurable_fst rows₀
      (Measurable.of_eval fun j=>(peek j.castSucc).continuous.measurable)
      S₁ (peek (Fin.last m)).continuous.measurable η).comp (measurable_const.prodMk measurable_id)
  have mM:=VisitTerminalRoughRowBank.measurable_rows ν O r l
    (mr.comp mO).aestronglyMeasurable (fun j=>((ml j).comp mO).aestronglyMeasurable)
  have bM:=VisitTerminalRoughRowBank.paid_rows ν O r l _ br bl
  have gM : ∀ᵐ t ∂ν,‖δ (O t)‖^2+‖h (O t)‖^2≤(C.q⁻¹)^23*(∑ j : Option Ix,‖M (O t) j‖^2) := by
    simpa only [M,VisitTerminalRoughRowBank.square_sum] using geom
  exact VisitTerminalRoughNativeCapFromRows.actual C μ hm f hf hf₀ h4 η i hη
    J hJ jPSD hJK hsqrt hp hI hK
    (VisitTerminalRoughRowBank.Fiber (V (Bool×Fin d)) (V (Option Bool×Fin d)))
    u δ h z M iu mδ mh mM eU eF eZ bu bz gM bM
end
end ColdStartV13.VisitTerminalRoughActualViewsCap
#print axioms ColdStartV13.VisitTerminalRoughActualViewsCap.actual
