import ColdStartV13.VisitActualPositionFisher
import ColdStartV13.VisitObservedPhaseWhite
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.SourceScheduledFisher

/-! The genuinely observed conditional-position heat score in the
successor source sharp functional. Independent observation noise
disappears on the old side by exact pushforward, leaving precisely
canonicalFisher rather than a separately named old density budget. -/
namespace ColdStartV13.V0808RetainedFisherRealization
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.OUProjection (memLp_condExp)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.HeatConditionalDissipation (heatJoint)
open ColdStartV13.ComparisonMomentStep (noisyPhase)
open ColdStartV13.SourcePhaseRetained (retainedPrior noisyPhase_eq_heatJoint_retained)
open ColdStartV13.TwoNoiseScoreProjection (earlyPhase latePhase)
open ColdStartV13.TwoNoiseScoreLaws (preheatLate)
open ColdStartV13.HeatNoiseScore (logDensityScore)
open ColdStartV13.SourcePhaseFisher (retainedPositionScore)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitActualPositionFisher (actual_noisy_position_fisher_precision exact_precision_coefficients)
open ColdStartV13.RetainedHeatNoiseScore (measurable_conditional_logScore)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise scheduledPreNoise_hasMoment)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.ComparisonPhaseMeasurable (parameterFisher parameterPhase parameterScore_agrees parameterPhase_apply_realized historyLength_half_eq)
open ColdStartV13.ComparisonEndpointKernels (preNoiseKernel preNoiseKernel_apply_realized)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length length_pos)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.SourcePhaseRetained (retainedPrior_hasMoment)
open private raw_position_mark_memLp first_memLp_of_hasMoment from ColdStartV13.VisitActualPositionFisher
open private relative_of_absolute from ColdStartV13.PositionFisherRefresh
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

def original (Q : Measure S) (ξ : ℝ) := (retainedPrior Q ξ).map Prod.swap
def retained (Q : Measure S) (ξ p : ℝ) :=
  ((original Q ξ).prod γ).map (preheatLate p⁻¹)
instance original_prob (Q : Measure S) [IsProbabilityMeasure Q] (ξ : ℝ) : IsProbabilityMeasure (original Q ξ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance

instance retained_prob (Q : Measure S) [IsProbabilityMeasure Q] (ξ p : ℝ) :
    IsProbabilityMeasure (retained Q ξ p) := by
  have m : Measurable (preheatLate (E:=X) p⁻¹) := by unfold preheatLate latePhase; fun_prop
  exact (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance

def mark (Q : Measure S) [IsProbabilityMeasure Q] (b ξ p : ℝ) (V : X→ℝ) (z : S) :=
  logDensityScore ((retained Q ξ p).condKernel z.2) (b^2) z.1+gradient V z.1

theorem early (Q : Measure S) [IsProbabilityMeasure Q] {b : ℝ} (hb : 0<b) (ξ : ℝ) :
    ((original Q ξ).prod γ).map (earlyPhase (b^2))=noisyPhase Q b ξ := by
  let R := retainedPrior Q ξ
  have e := noisyPhase_eq_heatJoint_retained Q hb.le ξ
  have h := congrArg (Measure.map (Prod.swap : S→S)) e
  unfold heatJoint at h
  rw [R.disintegrate R.condKernel] at h
  have hs : Measurable (fun z : S×X=>(z.1.1,z.1.2+Real.sqrt (b^2) • z.2)) := by fun_prop
  rw [Measure.map_map measurable_swap measurable_swap,Measure.map_map measurable_swap hs,
    show (Prod.swap : S→S) ∘ Prod.swap=id from funext (fun _=>rfl),Measure.map_id] at h
  rw [h]
  have hr := Measure.map_prod_map R γ measurable_swap (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id] at hr
  have he : Measurable (earlyPhase (E:=X) (b^2)) := by unfold earlyPhase; fun_prop
  change ((R.map Prod.swap).prod γ).map _=_
  rw [hr,Measure.map_map he (measurable_swap.prodMap measurable_id)]; rfl

/-- Exact heat-score comparison on the two original laws. -/
theorem physical (Q : Measure S) [IsProbabilityMeasure Q] (hQ : HasMoment Q)
    {b : ℝ} (hb : 0<b) (ξ : ℝ) {p : ℝ} (hp : 0<p)
    (V : X→ℝ) {L : NNReal} (hV : LipschitzWith L (gradient V)) :
    let Λ := noisyPhase Q b ξ
    let ν := momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))
    MemLp (mark Q b ξ p V) 2 ν ∧
      (∫ z,‖mark Q b ξ p V z‖^2 ∂ν)≤∫z,‖retainedPositionScore Q b ξ V z‖^2 ∂Λ := by
  intro Λ ν
  let R := original Q ξ
  let O := (R.prod γ).prod γ
  let H := earlyPhase (E:=X) (b^2)
  let N := observeMomentum (E:=X) (precisionGain p) (√(1-(precisionGain p)^2))
  let h := fun y : (S×X)×X=>(H y.1,y.2)
  let o := N ∘ h
  have mH : Measurable H := by unfold H earlyPhase; fun_prop
  have mN : Measurable N := by unfold N observeMomentum; fun_prop
  have mh : Measurable h := (mH.comp measurable_fst).prodMk measurable_snd
  have mo : Measurable o := mN.comp mh
  have e := early Q hb ξ
  have push : O.map h=Λ.prod γ := by
    have hmap := Measure.map_prod_map (R.prod γ) γ mH (measurable_id : Measurable (id : X→X))
    rw [Measure.map_id] at hmap
    exact hmap.symm.trans (congrArg (fun μ : Measure S=>μ.prod γ) e)
  have po : O.map o=ν := by
    rw [show o=N ∘ h from rfl,←Measure.map_map mN mh,push]; rfl
  have pold : O.map (H ∘ Prod.fst)=Λ := by
    rw [←Measure.map_map mH measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,e]
  have m1 : Measurable (fun z : S=>‖mark Q b ξ p V z‖^2) :=
    (((measurable_conditional_logScore (retained Q ξ p).condKernel (sq_pos_of_pos hb)).measurable.comp
      measurable_swap).add (hV.continuous.measurable.comp measurable_fst)).norm.pow_const 2
  have m0 : Measurable (fun z : S=>‖retainedPositionScore Q b ξ V z‖^2) :=
    (((measurable_conditional_logScore (retainedPrior Q ξ).condKernel (sq_pos_of_pos hb)).measurable.comp
      measurable_swap).add (hV.continuous.measurable.comp measurable_fst)).norm.pow_const 2
  have hm : Measurable (mark Q b ξ p V) :=
    ((measurable_conditional_logScore (retained Q ξ p).condKernel (sq_pos_of_pos hb)).measurable.comp
      measurable_swap).add (hV.continuous.measurable.comp measurable_fst)
  constructor
  · have hsw : LipschitzWith 1 (Prod.swap : S→S) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp [Prod.dist_eq,max_comm]
    have hx := first_memLp_of_hasMoment (map_lipschitz hsw (retainedPrior_hasMoment hQ ξ))
    have hraw := raw_position_mark_memLp R hx (b^2) hV.neg
    let A := fun z : (S×X)×X=> -(Real.sqrt (b^2))⁻¹ • z.1.2
    have hA : Integrable A O :=
      (((IsGaussian.integrable_id (μ:=γ)).smul (-(Real.sqrt (b^2))⁻¹)).comp_snd R).comp_fst γ
    have hLp : MemLp (TwoNoiseScoreProjection.rawRelativeScore (b^2) (-(gradient V)) ∘ Prod.fst) 2 O :=
      hraw.comp_fst γ
    have hS : Integrable (fun z : (S×X)×X=>(-(gradient V)) (o z).1) O := by
      have h := hA.sub (hLp.integrable (by norm_num))
      refine h.congr (ae_of_all _ (fun z=>?_))
      change A z-(A z-(-(gradient V)) (o z).1)=_
      abel
    have eqo : (fun z : (S×X)×X=>latePhase p⁻¹ (earlyPhase (b^2) z.1,z.2))=o := by
      funext z
      apply Prod.ext
      · rfl
      · change (Real.sqrt (1+p⁻¹))⁻¹ • (z.1.1.2+Real.sqrt p⁻¹ • z.2)=_
        rw [smul_add,smul_smul,(exact_precision_coefficients hp).2,(exact_precision_coefficients hp).1]; rfl
    have hl := TwoNoiseScoreLaws.late_absolute_score R (hx.integrable (by norm_num)) p⁻¹ (sq_pos_of_pos hb)
    dsimp only at hl
    rw [eqo] at hl
    have hrel := relative_of_absolute O mo hV.neg.continuous.stronglyMeasurable hA hS hl
    rw [←po]
    apply (memLp_map_measure_iff hm.aestronglyMeasurable mo.aemeasurable).2
    apply (memLp_condExp mo.comap_le hLp).ae_eq
    refine hrel.trans (ae_of_all _ (fun z=>?_))
    change logDensityScore ((retained Q ξ p).condKernel (latePhase p⁻¹ (earlyPhase (b^2) z.1,z.2)).2)
      (b^2) (o z).1-(-(gradient V)) (o z).1=mark Q b ξ p V (o z)
    rw [show latePhase p⁻¹ (earlyPhase (b^2) z.1,z.2)=o z from congrFun eqo z]
    exact sub_neg_eq_add _ _
  rw [←po,←pold,integral_map mo.aemeasurable m1.aestronglyMeasurable,
    integral_map (mH.comp measurable_fst).aemeasurable m0.aestronglyMeasurable]
  exact actual_noisy_position_fisher_precision Q hQ hb ξ hp hV

/-- The old side is the original executable's predictable Fisher,
on the actual retained history, with J=V and no extra heat at the
reference. -/
theorem scheduled {rows : ℕ} {q L : ℝ} (F : Frame rows q L X)
    (n : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (j : ℕ) {p : ℝ} (hp : 0<p)
    (V : X→ℝ) {K : NNReal} (hV : LipschitzWith K (gradient V)) :
    let Q := scheduledPreNoise F n ξ hist j
    let b := length (hist j).1 (hist j).2
    let ν := momentumObservedLaw (phaseLaw F n ξ hist (j+1)) (precisionGain p) (√(1-(precisionGain p)^2))
    MemLp (mark Q b ξ p V) 2 ν ∧
      (∫ z,‖mark Q b ξ p V z‖^2 ∂ν)≤canonicalFisher F n ξ V (j+1) (pastLengths (j+1) hist) := by
  intro Q b ν
  let a:=(pastLengths j hist,PhysicalLengthReplay.observedLengths hist j)
  have ha:a.2/2=b:=historyLength_half_eq j hist
  have hb:0<a.2/2:=by rw [ha]; exact length_pos _ _
  have hA:=parameterScore_agrees F n ξ j V a hb
  have hP:parameterPhase F n ξ j a=phaseLaw F n ξ hist (j+1):=parameterPhase_apply_realized F n ξ j hist
  have hQ:preNoiseKernel F n ξ j a=Q:=preNoiseKernel_apply_realized F n ξ j hist
  have hInt:=integral_congr_ae (hA.mono (fun _ e=>congrArg (fun x:X=>‖x‖^2) e))
  have ec(μ ν:Measure S)[IsProbabilityMeasure μ][IsProbabilityMeasure ν](eq:μ=ν):
      retainedPositionScore μ b ξ V=retainedPositionScore ν b ξ V:=by subst ν;rfl
  have pr:canonicalFisher F n ξ V (j+1) (pastLengths (j+1) hist)=
      ∫z,‖retainedPositionScore Q b ξ V z‖^2 ∂phaseLaw F n ξ hist (j+1):=by
    change parameterFisher F n ξ j V a=_
    unfold parameterFisher
    rw [hInt,ha,ec _ _ hQ,hP]
  rw [pr]
  exact physical Q (scheduledPreNoise_hasMoment F n ξ hist j) (length_pos _ _) ξ hp V hV

/-- The marginal used to specialize the jointly Borel conditional
kernel at the actual precision is *the same* under the physical
observed phase and the pre-position-heat retained prior. -/
theorem marginal (Q : Measure S) [IsProbabilityMeasure Q] {b : ℝ} (hb : 0<b)
    (ξ : ℝ) {p : ℝ} (hp : 0<p) :
    (momentumObservedLaw (noisyPhase Q b ξ) (precisionGain p) (√(1-(precisionGain p)^2))).map
      Prod.snd=(retained Q ξ p).fst := by
  let R := original Q ξ
  let H := earlyPhase (E:=X) (b^2)
  let W := preheatLate (E:=X) p⁻¹
  let N := observeMomentum (E:=X) (precisionGain p) (√(1-(precisionGain p)^2))
  have mH : Measurable H := by unfold H earlyPhase; fun_prop
  have mW : Measurable W := by unfold W preheatLate latePhase; fun_prop
  have mN : Measurable N := by unfold N observeMomentum; fun_prop
  have e := early Q hb ξ
  have r := Measure.map_prod_map (R.prod γ) γ mH (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id,e] at r
  have r' := Measure.map_prod_map (R.prod γ) γ (measurable_fst : Measurable (Prod.fst : S×X→S))
    (measurable_id : Measurable (id : X→X))
  rw [Measure.map_id,Measure.map_fst_prod,measure_univ,one_smul] at r'
  change (((noisyPhase Q b ξ).prod γ).map N).map Prod.snd=(((R.prod γ).map W).map Prod.fst)
  conv_lhs => rw [r,Measure.map_map mN (mH.prodMap measurable_id),
    Measure.map_map measurable_snd (mN.comp (mH.prodMap measurable_id))]
  conv_rhs => rw [r',Measure.map_map mW (measurable_fst.prodMap measurable_id),
    Measure.map_map measurable_fst (mW.comp (measurable_fst.prodMap measurable_id))]
  congr 1
  funext z
  change precisionGain p • z.1.1.2+Real.sqrt (1-(precisionGain p)^2) • z.2=
    (Real.sqrt (1+p⁻¹))⁻¹ • (z.1.1.2+Real.sqrt p⁻¹ • z.2)
  rw [smul_add,smul_smul,(exact_precision_coefficients hp).2,(exact_precision_coefficients hp).1]

#print axioms marginal
#print axioms physical
#print axioms scheduled
end
end ColdStartV13.V0808RetainedFisherRealization
