import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.VisitTerminalOriginalPhaseDensityFourth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
namespace ColdStartV13.VisitTerminalProjectedVectorFourth
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (absolute absolute_id)
open ColdStartV13.VisitTerminalRowMarkMoments (four)
open scoped ENNReal Gradient ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 820000

/-- Charge the actual native old position field only once, under the original
whole law. The cap is for the same f used in the canonical analytic frame;
any observed row, including the exact frozen (Y,N,O_h), contracts this fourth
without selecting or bounding any individual N fibre. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀x,0<f x){Q:ℝ}
    (hQ:0≤Q)(hq:fourth μ f≤ENNReal.ofReal Q)
    {Θ:Type*}[MeasurableSpace Θ]
    (O:((State d (m+1)×Space d)×Space d)→Θ)(_mO:Measurable O):
    let γ:=stdGaussian (Space d)
    let ν:=(μ.prod γ).prod γ
    let A:=fun z:(State d (m+1)×Space d)×Space d=>absolute f z.1.1
    let F:=ν[A|MeasurableSpace.comap O inferInstance]
    Integrable (fun z=>‖F z‖^4) ν ∧ (∫z,‖F z‖^4 ∂ν)≤Q:=by
  intro γ ν A F
  have raw:=VisitPostChartSpatialLaw.real_bound μ f hf hf₀ (fun _ _=>0) (fun _=>differentiable_const _)
    (fun _=>0) (fun _=>0) hq hQ
  have hRaw:Integrable (fun z=>‖absolute f z‖^4) μ ∧ (∫z,‖absolute f z‖^4 ∂μ)≤Q:=by
    simpa only [absolute_id f hf hf₀,add_zero,sub_zero,gradient_fun_const] using raw
  have cont:Continuous (absolute f):=by
    unfold absolute
    exact (VisitTerminalOriginalPhaseVectors.reshape (ContinuousLinearMap.inl ℝ _ _)).continuous.comp
      ((hf.log (fun x=>(hf₀ x).ne')).continuous_fderiv (by norm_num))
  have hF:MemLp A 4 ν:=((four cont.aestronglyMeasurable hRaw.1).comp_fst γ).comp_fst γ
  have iA:=hF.integrable_norm_pow (p:=4) (by norm_num)
  have cF:MemLp F 4 ν:=hF.condExp (by norm_num)
  refine ⟨cF.integrable_norm_pow (p:=4) (by norm_num),?_⟩
  have H:(∫z,‖F z‖^4 ∂ν)≤∫z,‖A z‖^4 ∂ν:=by
    have h':Integrable (fun z=>‖A z‖^((4:ℕ):ℝ)) ν:=by simpa only [Real.rpow_natCast] using iA
    simpa only [Real.rpow_natCast] using integral_norm_condExp_rpow_le
      (m:=MeasurableSpace.comap O inferInstance) (p:=((4:ℕ):ℝ)) (by norm_num) h'
  refine H.trans ?_
  rw [show (∫z,‖A z‖^4 ∂ν)=(∫z,‖absolute f z‖^4 ∂μ) from
    calc
      _ = ∫z:(State d (m+1)×Space d),‖absolute f z.1‖^4 ∂μ.prod γ := by
        simpa using integral_fun_fst (μ:=μ.prod γ) (ν:=γ) (fun z:State d (m+1)×Space d=>‖absolute f z.1‖^4)
      _ = _ := by simpa using integral_fun_fst (μ:=μ) (ν:=γ) (fun z:State d (m+1)=>‖absolute f z‖^4)]
  exact hRaw.2
end
end ColdStartV13.VisitTerminalProjectedVectorFourth
#print axioms ColdStartV13.VisitTerminalProjectedVectorFourth.actual
