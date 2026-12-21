import ColdStartV13.V0903QuantitativeLowerScore
import ColdStartV13.V0903ClockShearVector
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.VisitTerminalPhysicalDerivative
import ColdStartV13.VisitTerminalNativeRows

/-! The two original lower regressions at speeds zero and one use the
same observation map.  Their difference is exactly the old position
score regressed onto the physical three-row observation. -/
namespace ColdStartV13.V0903ClockLowerPosition
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalOriginalRead (Raw)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitPostChartFourthTransport (fourth)
open RelativeDeBruijn (densityLaw)
open ExponentialSquareMoment (HasMoment)
open V0903QuantitativeLowerScore (kept vector)
open V0903ClockShearVector (spatial test)
open scoped RealInnerProductSpace Gradient ENNReal MeasureTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "O" => X×(X×X)
local notation "A" => Raw m d
local notation "γ" => stdGaussian X

theorem difference (F:O→ℝ)(df:Differentiable ℝ F)(pf:∀w,0<F w)
    (J:X→ℝ)(dj:Differentiable ℝ J)(w:O):
    vector F J 0 w-vector F J 1 w=spatial F w+gradient J w.1:=by
  apply ext_inner_right ℝ
  intro q
  have e(c:ℝ):inner ℝ (vector F J c w) q=
      fderiv ℝ (log ∘ F) w (-c • q,q,0)+V0903QuantitativeSecondJet.base J c q w:=by
    unfold vector
    rw [toDual_symm_apply]
    exact V0903QuantitativeSecondJet.observed_test F df pf J dj c q w
  rw [inner_sub_left,inner_add_left,e,e,test,inner_gradient_left]
  simp only [neg_zero,zero_smul,neg_smul,one_smul,V0903QuantitativeSecondJet.base,
    zero_mul,one_mul,sub_zero]
  have hz:((0,q,0):O)-(-q,q,0)=(q,0,0):=by ext <;> simp
  have h:=congrArg (fderiv ℝ (log ∘ F) w) hz
  rw [map_sub] at h
  change _=fderiv ℝ (log ∘ F) w ((q,0,0):O)+fderiv ℝ J w.1 q
  linarith only [h]

/-- Subtract on the same original probability space and the same kept
sigma-algebra. No pointwise-compatible versions of the CE are required. -/
theorem regress {B:Type*}[MeasurableSpace B](P:Measure B)[IsProbabilityMeasure P]
    (T:B→O)(M U:B→X)(F:O→ℝ)(df:Differentiable ℝ F)(pf:∀w,0<F w)
    (J:X→ℝ)(dj:Differentiable ℝ J)
    (h:∀c:ℝ,MemLp (M-c • U) 2 P ∧ P[M-c • U|MeasurableSpace.comap T inferInstance]=ᵐ[P] vector F J c ∘ T):
    MemLp U 2 P ∧ P[U|MeasurableSpace.comap T inferInstance]=ᵐ[P] fun z=>spatial F (T z)+gradient J (T z).1:=by
  obtain ⟨i0,c0⟩:=h 0
  obtain ⟨i1,c1⟩:=h 1
  simp only [zero_smul,sub_zero] at i0 c0
  simp only [one_smul] at i1 c1
  have de:M-(M-U)=U:=by abel
  refine ⟨de ▸ i0.sub i1,?_⟩
  have cs:=condExp_sub (m:=MeasurableSpace.comap T inferInstance)
    (i0.integrable (by norm_num)) (i1.integrable (by norm_num))
  rw [de] at cs
  filter_upwards [cs,c0,c1] with z hc h0 h1
  exact hc.trans (by rw [Pi.sub_apply,h0,h1];exact difference F df pf J dj (T z))

theorem actual (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)(f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128)(b σ:ℝ)
    (F:O→ℝ)(cf:ContDiff ℝ 2 F)(pF:∀z,0<F z)
    (J:X→ℝ)(dj:Differentiable ℝ J){L:NNReal}(lj:LipschitzWith L (gradient J))
    {K:ℝ}(hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r):
    let T:=kept (d:=d) (ncol η i) (act η) b σ
    let P:=(μ.prod γ).prod γ
    let N:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let U:=fun z:A=>position f J z.1.1
    P.map T=densityLaw N F →
    MemLp U 2 P ∧ P[U|MeasurableSpace.comap T inferInstance]=ᵐ[P]
      fun z=>spatial F (T z)+gradient J (T z).1:=by
  intro T P N U law
  apply regress P T (fun z:A=>momentum f (ncol η i) z.1.1) U F (cf.differentiable (by norm_num)) pF J dj
  exact fun c=>V0903QuantitativeLowerScore.actual μ hm f lf df pf h4 η i mass b σ c F cf pF J dj lj hK r bd law

/-- The whole lower relative position score, integrated at p, is paid by the
conditional old position square on the authentic spare at p+2. -/
theorem energy (μ:Measure S)[IsProbabilityMeasure μ](hm:HasMoment μ)(f:S→ℝ)
    (lf:μ=densityLaw (vol d (m+1)) f)(df:ContDiff ℝ 2 f)(pf:∀z,0<f z)(h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (F:O→ℝ)(cf:ContDiff ℝ 2 F)(pF:∀z,0<F z)
    (J:X→ℝ)(dj:Differentiable ℝ J){L:NNReal}(lj:LipschitzWith L (gradient J))
    {K:ℝ}(hK:0≤K)(r:ℕ)(bd:∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r):
    let χ:=(VisitTerminalPaddedFrame.rho η)⁻¹^2
    let b:=VisitTerminalRankLift.gain p
    let σ:=VisitTerminalFixedHClock.noiseSD χ 0 p
    let T:=kept (d:=d) (ncol η i) (act η) b σ
    let P:=(μ.prod γ).prod γ
    let N:=(volume:Measure X).prod ((volume:Measure X).prod volume)
    let Y:=fun z:S=>z.1
    let D:=fun z:S=>fun j:Fin m=>VisitNativeTraceRead.peek j.castSucc z
    let Z:=VisitNativeTraceRead.peek (Fin.last m) (d:=d)
    let H:=VisitTerminalCalibratedDirect.hi Y D Z η (p+2)
    let U:=position f J
    P.map T=densityLaw N F →
    (∫⁻w,ENNReal.ofReal (‖spatial F w+gradient J w.1‖^2) ∂P.map T)≤
      ENNReal.ofReal (VisitTerminalProjectedLaw.cost (μ.prod γ) H (U ∘ Prod.fst)):=by
  intro χ b σ T P N Y D Z H U law
  let lo:=VisitTerminalCalibratedDirect.lo Y D Z η i 0 p
  let a:=(MeasurableEquiv.prodAssoc : (X×X)×X≃ᵐO)
  have eq:(T:_→_)=a ∘ lo:=by
    funext z
    let n:=ncol η i
    have h:=VisitTerminalFrozenSide.readout (act η) (VisitTerminalPaddedFrame.ldir η) n χ p 0 z.1 z.2
    have hl:=VisitTerminalOriginalReadSameLo.actual η i 0 p z
    have proj:VisitTerminalReadGeometry.path (VisitTerminalPaddedFrame.ldir η) (act η) χ p 0=(b • act η,σ):=by
      simp only [VisitTerminalReadGeometry.path,zero_smul,add_zero];rfl
    rw [proj] at h
    exact h.trans (congrArg a hl)
  have ce:=actual μ hm f lf df pf h4 η i mass b σ F cf pF J dj lj hK r bd law
  let W:=fun w:O=>spatial F w+gradient J w.1
  have msp:Measurable (spatial F):=(toDual ℝ X).symm.continuous.measurable.comp
    (((ContinuousLinearMap.compL ℝ X O ℝ).flip (inl ℝ X (X×X))).continuous.measurable.comp
      (measurable_fderiv ℝ _))
  have mW:Measurable W:=msp.add (lj.continuous.measurable.comp measurable_fst)
  have ee:MeasurableSpace.comap T inferInstance=MeasurableSpace.comap lo inferInstance:=by
    rw [eq,←MeasurableSpace.comap_comp,a.measurableEmbedding.comap_eq]
  have c0:=ce.2
  change P[(fun z:A=>U z.1.1)|MeasurableSpace.comap T inferInstance]=ᵐ[P] W ∘ T at c0
  have i0:=OUProjection.memLp_condExp T.continuous.measurable.comap_le ce.1
  have v:=VisitTerminalOriginalPhaseVectors.actual μ hm f df pf h4 J lj
  have iU:MemLp U 2 μ:=v.2.2.2.2.mono_exponent (by norm_num)
  have bound:=VisitTerminalNativeRows.actual μ Y measurable_fst η i mass D
    (Measurable.of_eval (fun j:Fin m=>(VisitNativeTraceRead.peek j.castSucc).continuous.measurable))
    Z Z.continuous.measurable U v.2.2.2.1.measurable iU (h:=0) le_rfl (by norm_num) hp (by norm_num)
  change VisitTerminalProjectedLaw.cost P lo (fun z:A=>U z.1.1)≤VisitTerminalProjectedLaw.cost (μ.prod γ) H (U ∘ Prod.fst) at bound
  apply le_trans _ (ENNReal.ofReal_le_ofReal bound)
  unfold VisitTerminalProjectedLaw.cost
  rw [←ee,ofReal_integral_eq_lintegral_ofReal (i0.integrable_norm_pow' (p:=2))
    (ae_of_all _ (fun _=>sq_nonneg _)),lintegral_map (mW.norm.pow_const 2).ennreal_ofReal T.continuous.measurable]
  exact (lintegral_congr_ae (c0.symm.mono (fun _ h=>congrArg (fun v:X=>ENNReal.ofReal (‖v‖^2)) h))).le

end
end ColdStartV13.V0903ClockLowerPosition
#assert_standard_axioms ColdStartV13.V0903ClockLowerPosition.difference
#assert_standard_axioms ColdStartV13.V0903ClockLowerPosition.actual

#assert_standard_axioms ColdStartV13.V0903ClockLowerPosition.energy
