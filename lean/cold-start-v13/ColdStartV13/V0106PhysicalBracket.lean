import ColdStartV13.V0106RefreshScores
import ColdStartV13.V0106RefreshBorel
import ColdStartV13.VisitTerminalBracketEndpointBudget

/-! The pre-refresh pairing has a Borel version at all positive
precisions, including the small strip below 10 created by transport. -/
namespace ColdStartV13.V0106PhysicalBracket
open MeasureTheory ProbabilityTheory InnerProductSpace Set Real
open VisitArrayConditioning VisitObservedPhaseWhite VisitSparePhysical V0106RefreshScores
open V0808RetainedFisherRealization ComparisonMomentStep VisitPrecisionAverage
open VisitTerminalRefreshPrecision OuterTableColumns ComparisonEndpointKernels
open ComparisonPhaseMeasurable TwoNoiseScoreLaws TwoNoiseScoreProjection
open VisitEdropInitialConditionalMarks
open scoped ENNReal ProbabilityTheory Gradient RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

private def pos (p : ℝ) := if 0<p then p else 1
private theorem mpos : Measurable pos := measurable_id.ite measurableSet_Ioi measurable_const
private theorem pos_pos (p : ℝ) : 0<pos p := by unfold pos; split <;> positivity
private theorem pos_eq {p : ℝ} (hp : 0<p) : pos p=p := ite_eq_left hp

private def pre (P : Measure S) [IsProbabilityMeasure P] (ξ : ℝ) : Kernel ℝ S :=
  parameterMap (Kernel.const ℝ ((original P ξ).prod (stdGaussian X)))
    (fun w=>preheatLate (pos w.1)⁻¹ w.2) (by
      have : Measurable (fun w : ℝ×(S×X)=>(pos w.1)⁻¹) := (mpos.comp measurable_fst).inv
      unfold preheatLate latePhase;fun_prop)
private instance (P : Measure S) [IsProbabilityMeasure P] (ξ : ℝ) : IsMarkovKernel (pre P ξ) := by
  unfold pre;infer_instance

private def obs (Λ : Measure S) [IsProbabilityMeasure Λ] : Kernel ℝ S :=
  parameterMap (Kernel.const ℝ (Λ.prod (stdGaussian X)))
    (fun w=>observeMomentum (precisionGain (pos w.1)) (√(1-(precisionGain (pos w.1))^2)) w.2)
    (by have := mpos;unfold observeMomentum precisionGain;fun_prop)
private instance (P : Measure S) [IsProbabilityMeasure P] : IsMarkovKernel (obs P) := by
  unfold obs;infer_instance

private theorem smoothZ (Λ : Measure S) [IsProbabilityMeasure Λ] :
    Measurable (fun w:ℝ×S=>sourceZ Λ (pos w.1) w.2) := by
  let β := fun z : ℝ×X=>precisionGain (pos z.1)
  let K : Kernel (ℝ×X) X := Λ.condKernel.comap (Prod.snd : ℝ×X→X) measurable_snd
  have hm : Measurable β := by unfold β precisionGain;have := mpos;fun_prop
  have hβ (z : ℝ×X) : (β z)^2<1 := by
    have hp := pos_pos z.1
    change (√(pos z.1/(1+pos z.1)))^2<1
    rw [sq_sqrt (by positivity)]
    exact (div_lt_one (by linarith)).2 (by linarith)
  simp_rw [sourceZ_eq]
  exact (VisitTerminalBorelJets.z_joint K β hm hβ).comp
    (show Measurable (fun w : ℝ×S=>((w.1,w.2.1),w.2.2)) from by fun_prop)

theorem sourceZ_measurable (Λ : Measure S) [IsProbabilityMeasure Λ] {r : ℝ} (hr : 0<r) :
    Measurable (sourceZ Λ r) := by
  have h := (smoothZ Λ).comp ((measurable_const (a:=r)).prodMk (measurable_id : Measurable (id : S→S)))
  simpa only [Function.comp_apply,pos_eq hr,id_eq] using (show Measurable (fun z:S=>sourceZ Λ (pos r) z) from h)

private theorem cond_congr (P Q : Measure S) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : P=Q) (x : X) : P.condKernel x=Q.condKernel x := by subst Q;rfl

/-- Existence is used only for a measurable extension outside the
physical domain. On every positive precision the number is fixed
pointwise, not just a.e. for a particular weight. -/
theorem borel (P : Measure S) [IsProbabilityMeasure P] {b : ℝ} (hb : 0<b) (ξ : ℝ)
    {V : X→ℝ} (hV : ContDiff ℝ 1 V) :
    ∃ B : ℝ→ℝ, Measurable B ∧ ∀p,0<p→ B p=physical P b ξ p V := by
  let Λ := noisyPhase P b ξ
  let : IsProbabilityMeasure Λ := noisyPhase_probability P b ξ
  let K := pre P ξ
  let M := obs Λ
  let U := fun w : ℝ×S=>parameterHeatScore K.condKernel (fun _=>b^2) ((w.1,w.2.2),w.2.1)+gradient V w.2.1
  let Z := fun w : ℝ×S=>sourceZ Λ (pos w.1) w.2
  have hG : Measurable (gradient V) := by
    change Measurable ((toDual ℝ X).symm ∘ fderiv ℝ V)
    exact (toDual ℝ X).symm.continuous.measurable.comp (hV.continuous_fderiv (by norm_num)).measurable
  have hU : Measurable U :=
    ((parameterHeatScore_measurable K.condKernel (v:=fun _=>b^2) measurable_const).comp
        (show Measurable (fun w:ℝ×S=>((w.1,w.2.2),w.2.1)) from by fun_prop)).add
      (hG.comp (measurable_fst.comp measurable_snd))
  have hZ : Measurable Z := smoothZ Λ
  have hi : Measurable (fun w=>inner ℝ (U w) (Z w)) := continuous_inner.measurable.comp (hU.prodMk hZ)
  refine ⟨fun p=>∫z,⟪U (p,z),Z (p,z)⟫ ∂M p, (hi.stronglyMeasurable.integral_kernel_prod_right' (κ:=M)).measurable,?_⟩
  intro p hp
  have eK : K p=retained P ξ p := by
    change pre P ξ p=_
    rw [pre,parameterMap_apply,Kernel.const_apply]
    change Measure.map (preheatLate (pos p)⁻¹) _=_
    rw [pos_eq hp];rfl
  have eM : M p=observed Λ (precisionGain p) := by
    change obs Λ p=_
    rw [obs,parameterMap_apply,Kernel.const_apply]
    change Measure.map (observeMomentum (E:=X) (precisionGain (pos p)) (√(1-(precisionGain (pos p))^2))) (Λ.prod (stdGaussian X))=observed Λ (precisionGain p)
    simp only [pos_eq hp];rfl
  have hm : (M p).map Prod.snd=K.fst p := by
    rw [eM,Kernel.fst_apply,eK]
    exact marginal P hb ξ hp
  have hc := Kernel.condKernel_apply_eq_condKernel K p
  have h := ae_of_ae_map measurable_snd.aemeasurable (hm.symm ▸ hc)
  change (∫z,⟪U (p,z),Z (p,z)⟫ ∂M p)=∫z,⟪_,_⟫ ∂observed Λ (precisionGain p)
  rw [←eM]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  change inner ℝ (parameterHeatScore K.condKernel (fun _=>b^2) ((p,z.2),z.1)+gradient V z.1)
    (sourceZ Λ (pos p) z)=inner ℝ (mark P b ξ p V z) (sourceZ Λ p z)
  rw [pos_eq hp,parameterHeatScore,ite_eq_left (sq_pos_of_pos hb),hz,cond_congr _ _ eK]
  rfl

theorem actual (P : Measure S) [IsProbabilityMeasure P] {b ξ L S₀ : ℝ} (hb : 0<b)
    (hξ : 0≤ξ) (hL : 1≤L) {V : X→ℝ} (hV : ContDiff ℝ 1 V) (hS : 0≤S₀)
    (hB : ∀r∈Icc (refresh (log (1+ξ)/2) 10) (endPoint L), |physical P b 0 r V|≤S₀) :
    |(∫p,physical P b ξ p V ∂bracketMeasure L)-
      (∫p,physical P b 0 p V ∂bracketMeasure L)| ≤
      (log (1+ξ)/2)*S₀*V0106RefreshWeight.coeff (endPoint L)/normalization L := by
  let t:=log (1+ξ)/2
  have ht : 0≤t := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  obtain ⟨B,mB,eB⟩ := borel P hb 0 hV
  have hr := refresh_pos ht (by norm_num : (0:ℝ)<10)
  have h := V0106RefreshBorel.actual B mB ht hL hS (fun u hu=>by rw [eB u (hr.trans_le hu.1)];exact hB u hu)
  have hs : ∀ᵐ p ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have e0 : (∫p,physical P b 0 p V ∂bracketMeasure L)=average L B := by
    rw [← VisitTerminalBracketEndpointBudget.bracket_eq hL]
    exact integral_congr_ae (hs.mono (fun p hp=>(eB p (by linarith [hp.1])).symm))
  have e1 : (∫p,physical P b ξ p V ∂bracketMeasure L)=average L (pairing B t) := by
    rw [← VisitTerminalBracketEndpointBudget.bracket_eq hL]
    apply integral_congr_ae
    filter_upwards [hs] with p hp
    have hpp : 0<p := by linarith [hp.1]
    rw [physical_refresh P b hξ hpp V]
    change exp (-t)*physical P b 0 (refresh t p) V=exp (-t)*B (refresh t p)
    rw [eB _ (refresh_pos ht hpp)]
  rw [e0,e1]
  exact h
end
end ColdStartV13.V0106PhysicalBracket
#assert_standard_axioms ColdStartV13.V0106PhysicalBracket.actual
