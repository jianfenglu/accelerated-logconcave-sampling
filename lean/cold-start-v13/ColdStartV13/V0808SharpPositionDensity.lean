import ColdStartV13.V0808SharpPositionSuccessor
import ColdStartV13.VisitRefreshedJointScore
import ColdStartV13.VisitRefreshedJointDensity

/-! The physical observed phase is itself a genuine two-noise law. Hence
the prepared conditional position score used in the sharp history is the
position derivative of every positive smooth density version of that
law. The particular density below is explicit; no new representation
assumption is needed to obtain it. -/
namespace ColdStartV13.V0808SharpPositionDensity
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.V0808RetainedFisherRealization (original retained mark early)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.ComparisonMomentStep (noisyPhase physicalNoises)
open ColdStartV13.TwoNoiseScoreProjection (earlyPhase)
open ColdStartV13.VisitActualPositionFisher (exact_precision_coefficients)
open ColdStartV13.VisitRefreshedJointScore (physical_joint_tested_score)
open ColdStartV13.VisitRefreshedJointDensity (jointRefreshedDensity actual_refreshed_joint_density)
open private raw_maps_to_phase from ColdStartV13.VisitRefreshedJointScore
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X
local notation "VV" => (Measure.prod (volume : Measure X) (volume : Measure X))

theorem observed (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b)(ξ:ℝ){p:ℝ}(hp:0<p):
    momentumObservedLaw (noisyPhase Q b ξ) (precisionGain p) (√(1-(precisionGain p)^2))=
      noisyPhase (original Q ξ) b p⁻¹:=by
  let R:=original Q ξ
  let H:=earlyPhase (E:=X) (b^2)
  let N:=observeMomentum (E:=X) (precisionGain p) (√(1-(precisionGain p)^2))
  have mh:Measurable H:=by unfold H earlyPhase;fun_prop
  have mn:Measurable N:=by unfold N observeMomentum;fun_prop
  have e:((R.prod γ).map H)=noisyPhase Q b ξ:=early Q hb ξ
  have pr:=Measure.map_prod_map (R.prod γ) γ mh (measurable_id : Measurable (id:X→X))
  rw [Measure.map_id] at pr
  change ((noisyPhase Q b ξ).prod γ).map N=noisyPhase R b p⁻¹
  rw [←e,pr,Measure.map_map mn (mh.prodMap measurable_id),←raw_maps_to_phase R b p⁻¹]
  congr 1
  funext z
  apply Prod.ext
  · change z.1.1.1+Real.sqrt (b^2) • z.1.2=z.1.1.1+b • z.1.2
    rw [Real.sqrt_sq hb.le]
  · change precisionGain p • z.1.1.2+Real.sqrt (1-(precisionGain p)^2) • z.2=
      (Real.sqrt (1+p⁻¹))⁻¹ • (z.1.1.2+Real.sqrt p⁻¹ • z.2)
    rw [smul_add,smul_smul,(exact_precision_coefficients hp).2,(exact_precision_coefficients hp).1]

def position (a:S→ℝ)(V:X→ℝ)(z:S):X:=
  (toDual ℝ X).symm ((fderiv ℝ (fun q=>Real.log (a q)) z).comp (ContinuousLinearMap.inl ℝ X X))+
    gradient V z.1

theorem identifies (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b)(ξ:ℝ){p:ℝ}(hp:0<p)
    (V:X→ℝ)(a:S→ℝ)(da:Differentiable ℝ a)(pa:∀z,0<a z):
    let ν:=momentumObservedLaw (noisyPhase Q b ξ) (precisionGain p) (√(1-(precisionGain p)^2))
    ν=(VV).withDensity (fun z=>ENNReal.ofReal (a z))→position a V=ᵐ[ν] mark Q b ξ p V:=by
  intro ν hν
  have law:=observed Q hb ξ hp
  have h:=physical_joint_tested_score (original Q ξ) hb (inv_pos.mpr hp) da pa (law.symm.trans hν)
  dsimp only at h
  rw [←law] at h
  filter_upwards [h] with z hz
  unfold position mark
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [toDual_symm_apply]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,retained,inner_zero_right,add_zero] using hz v 0

theorem actual (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b)(ξ:ℝ){p:ℝ}(hp:0<p)(V:X→ℝ):
    let a:=jointRefreshedDensity (original Q ξ) b p⁻¹
    let ν:=momentumObservedLaw (noisyPhase Q b ξ) (precisionGain p) (√(1-(precisionGain p)^2))
    ContDiff ℝ 2 a ∧ (∀z,0<a z) ∧ ν=(VV).withDensity (fun z=>ENNReal.ofReal (a z)) ∧
      position a V=ᵐ[ν] mark Q b ξ p V:=by
  intro a ν
  obtain ⟨da,pa,l⟩:=actual_refreshed_joint_density (original Q ξ) hb (inv_pos.mpr hp)
  have law:= (observed Q hb ξ hp).trans l
  exact ⟨da,pa,law,identifies Q hb ξ hp V a (da.differentiable (by norm_num)) pa law⟩

end
end ColdStartV13.V0808SharpPositionDensity
#assert_standard_axioms ColdStartV13.V0808SharpPositionDensity.identifies
#assert_standard_axioms ColdStartV13.V0808SharpPositionDensity.actual
