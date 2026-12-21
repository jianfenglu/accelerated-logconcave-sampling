import ColdStartV13.V0106PhysicalBracket
import ColdStartV13.KineticReferenceScore
import ColdStartV13.KineticSourceHeatRule

/-! The two energies controlling the entire widened precision bracket
are the true intermediate position Fisher and conditional momentum KL,
not those of a Gaussian replacement or of the original input. -/
namespace ColdStartV13.V0106RefreshEnvelope
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Real Filter
open VisitArrayConditioning V0106RefreshScores VisitSparePhysical V0808RetainedFisherRealization
open RetainedWarmLikelihood VisitActualPhaseMomentumL2 VisitFullMomentumHeatScore
open VisitEdropInitialConditionalMarks SourcePhaseFisher SourcePhaseRetained VisitObservedPhaseWhite
open ComparisonMomentStep ExponentialSquareMoment VisitTerminalRefreshPrecision
open HeatTail GibbsCurvature V13HeatRule HeatNoiseScore TwoNoiseScoreProjection
open VisitPrecisionAverage OuterTableColumns
open scoped ENNReal ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem momentum (Λ : Measure S) [IsProbabilityMeasure Λ] {r : ℝ} (hr : 0<r)
    (hK : klDiv Λ (Λ.fst.prod γ)≠⊤) :
    let M := observed Λ (precisionGain r)
    MemLp (sourceZ Λ r) 2 M ∧ (∫z,‖sourceZ Λ r z‖^2 ∂M) ≤ 2*(r+1)*(klDiv Λ (Λ.fst.prod γ)).toReal := by
  intro M
  let K := Λ.condKernel
  let β := precisionGain r
  have hb : 0<β := sqrt_pos.mpr (div_pos hr (by linarith))
  have hb1 : β≤1 := by
    have h : β^2≤1 := (sq_sqrt (div_nonneg hr.le (by linarith : 0≤1+r))).le.trans ((div_le_one (by linarith)).2 (by linarith))
    nlinarith only [h,sq_nonneg (β-1)]
  have hM : M=Λ.fst⊗ₘfibre K β := actual_observed_cond Λ hb hb1
  have hK' : klDiv Λ (Λ.fst.prod γ)=∫⁻x,klDiv (K x) γ ∂Λ.fst := by
    have h := TauCetiPort.klDiv_compProd_eq_add_lintegral (μ:=Λ.fst) (ν:=Λ.fst) (κ:=K) (η:=Kernel.const X γ)
    simpa only [Λ.disintegrate K,Measure.compProd_const,Kernel.const_apply,klDiv_self,zero_add] using h
  have hkM : Measurable (fun x=>klDiv (K x) γ) := by
    simpa only [Kernel.const_apply] using Kernel.measurable_klDiv K (Kernel.const X γ)
  have hm := V0106PhysicalBracket.sourceZ_measurable Λ hr
  let G := fun z=>‖sourceZ Λ r z‖^2
  have mG : Measurable G := hm.norm.pow_const 2
  have hC : 0≤2*(r+1) := by positivity
  have he : (∫⁻z, ENNReal.ofReal (G z) ∂M)≤ ENNReal.ofReal (2*(r+1))*klDiv Λ (Λ.fst.prod γ) := by
    rw [hM,Measure.lintegral_compProd mG.ennreal_ofReal,hK',←lintegral_const_mul _ hkM]
    apply lintegral_mono_ae
    filter_upwards [ae_lt_top hkM (hK' ▸ hK)] with x hx
    have h := actual_precision_score_energy (K x) hr hx.ne
    have hi := (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).1 h.1
    rw [fibre_eq K hb hb1]
    simp only [G,sourceZ,LinearIsometryEquiv.norm_map]
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _),
      ←ENNReal.ofReal_toReal hx.ne,←ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h.2
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) he
  have hi := (lintegral_ofReal_ne_top_iff_integrable mG.aestronglyMeasurable (ae_of_all _ fun z=>sq_nonneg _)).1 hf
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi,?_⟩
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at hh
  change (∫z, G z ∂M)≤_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>sq_nonneg _) mG.aestronglyMeasurable]
  exact hh

/-- Uniform estimate on the unrefreshed pairing down to every positive
precision. No artificial cutoff at 10 is applied on the moved endpoint. -/
theorem bound (P : Measure S) [IsProbabilityMeasure P] (hP : HasMoment P)
    {b r M : ℝ} (hb : 0<b) (hr : 0<r) (hM : r≤M) (hm : 1≤M)
    {V : X→ℝ} {C : NNReal} (hV : LipschitzWith C (gradient V))
    (hK : klDiv (noisyPhase P b 0) ((noisyPhase P b 0).fst.prod γ)≠⊤) :
    let Λ := noisyPhase P b 0
    let I := ∫z,‖retainedPositionScore P b 0 V z‖^2 ∂Λ
    let K := (klDiv Λ (Λ.fst.prod γ)).toReal
    |V0106RefreshScores.physical P b 0 r V|≤(1+M)*(I+K) := by
  intro Λ I K
  let : IsProbabilityMeasure Λ := noisyPhase_probability P b 0
  let ν := observed Λ (precisionGain r)
  let U := V0808RetainedFisherRealization.mark P b 0 r V
  let Z := sourceZ Λ r
  have hu := V0808RetainedFisherRealization.physical P hP hb 0 hr V hV
  have hz := momentum Λ hr hK
  have hcs := (VisitAdjointHilbertPair.inner_pair_energy ν U Z hu.1 hz.1).2
  have hI : 0≤I := integral_nonneg (fun _=>sq_nonneg _)
  have hK₀ : 0≤K := ENNReal.toReal_nonneg
  have hA : ∫z,‖Z z‖^2 ∂ν≤(1+M)^2*K := hz.2.trans (mul_le_mul_of_nonneg_right (by
    nlinarith only [hM,hm,mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0≤M+1)]) hK₀)
  have hB : sqrt ((1+M)^2*K)=(1+M)*sqrt K := by rw [sqrt_mul (sq_nonneg _),sqrt_sq (by linarith)]
  have hroot : sqrt I*sqrt K≤I+K := by
    nlinarith only [sq_nonneg (sqrt I-sqrt K),sq_sqrt hI,sq_sqrt hK₀,hI,hK₀]
  calc
    _ ≤ sqrt (∫z,‖U z‖^2 ∂ν)*sqrt (∫z,‖Z z‖^2 ∂ν) := hcs
    _ ≤ sqrt I * sqrt ((1+M)^2*K) := mul_le_mul (sqrt_le_sqrt hu.2) (sqrt_le_sqrt hA) (sqrt_nonneg _) (sqrt_nonneg _)
    _ = (1+M)*(sqrt I*sqrt K) := by rw [hB];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by linarith)

theorem charged (P : Measure S) [IsProbabilityMeasure P] (hP : HasMoment P)
    {b ξ L : ℝ} (hb : 0<b) (hξ : 0≤ξ) (hL : 1≤L)
    {V : X→ℝ} (hV : ContDiff ℝ 1 V) {C : NNReal} (hLip : LipschitzWith C (gradient V))
    (hK : klDiv (noisyPhase P b 0) ((noisyPhase P b 0).fst.prod γ)≠⊤) :
    let Λ := noisyPhase P b 0
    let I := ∫z,‖retainedPositionScore P b 0 V z‖^2 ∂Λ
    let K := (klDiv Λ (Λ.fst.prod γ)).toReal
    let M := endPoint L
    |(∫p,V0106RefreshScores.physical P b ξ p V ∂bracketMeasure L)-(∫p,V0106RefreshScores.physical P b 0 p V ∂bracketMeasure L)|≤
      (log (1+ξ)/2)*((1+M)*(I+K))*V0106RefreshWeight.coeff M/normalization L := by
  intro Λ I K M
  have hI : 0≤I := integral_nonneg (fun _=>sq_nonneg _)
  have hK' : 0≤K := ENNReal.toReal_nonneg
  have hM : 1≤M := by dsimp [M,endPoint];linarith
  have ht : 0≤log (1+ξ)/2 := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  exact V0106PhysicalBracket.actual P hb hξ hL hV (mul_nonneg (by linarith) (add_nonneg hI hK'))
    (fun p hp=>bound P hP hb ((refresh_pos ht (by norm_num : (0:ℝ)<10)).trans_le hp.1) hp.2 hM hLip hK)

end
end ColdStartV13.V0106RefreshEnvelope
#assert_standard_axioms ColdStartV13.V0106RefreshEnvelope.charged
