import ColdStartV13.V0808MixedT4LowerRowLaw
import ColdStartV13.VisitSelectedMomentumQ
/-! The actual lower native density determines the physical momentum block.
This stage works one p at a time on the common genuine retained
(position, erased-array) law; it does not switch to a different x law. -/
namespace ColdStartV13.V0808MixedT4PhysicalLower
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.VisitSelectedMomentumQ (momentum_block_q_of_section)
open ColdStartV13.VisitMomentumRegression (absoluteGain physicalMomentumPotential physical_momentum_contDiff
  physicalMomentumLaw physicalNoiseVariance physical_law_is_absolute_observation physical_noise_lower scaledPrior)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldScheduledOU (density_unique)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem log_smooth (D : Inputs d) {E : D.Ambient≃D.Ambient} {p t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) (b : D.Erased) :
    ContDiff ℝ 2 (loLog D t rp.fullDensity b) := by
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  obtain ⟨hQ,hQP⟩ := gaussian_density_contDiff_pos D.reference hr
  have hR : ContDiff ℝ 2 (fun z : S=>restore D.spare (b,z)) := by
    change ContDiff ℝ 2 (fun z : S=>(z.1,b+rootLift D.spare z.2))
    exact contDiff_fst.prodMk
      (contDiff_const.add ((rootLift (d:=d) D.spare).contDiff.comp contDiff_snd))
  have hF : ContDiff ℝ 2 (normalized D.spare rp.fullDensity b) :=
    (rp.fullSmooth.comp hR).div_const _
  have hJ : ContDiff ℝ 2 (fun z : S=>D.heatField t b z.1) := by
    unfold Inputs.heatField heatRef
    exact (((hQ.of_le (by norm_num)).comp (contDiff_fst.add contDiff_const)).log
      (fun z=>(hQP _).ne')).neg
  unfold loLog
  exact ((hF.log (fun z=>(div_pos (rp.fullPos _) (rp.sideMassPos b)).ne')).add hJ).sub
    ((stdDensity_contDiff.comp contDiff_snd).log (fun z=>(stdDensity_pos z.2).ne'))

theorem point_block (D : Inputs d) {E : D.Ambient≃D.Ambient} {p v t : ℝ}
    (rp : D.Factor E p) (rv : D.Factor E v) (hp : 10≤p)
    (hc : 0≤D.retainedMass) (hc' : D.retainedMass≤1/128)
    (ht : t∈Icc (0:ℝ) (1/2)) (r : X×D.Erased)
    (hr : ∀ o, rp.fullDensity (restore D.spare (r.2,(r.1,o))) /
      row D.spare r.2 rp.fullDensity r.1 = spareDensity D (K D rv) p r o) (o : X) :
    momentumBlock (momScore (loLog D t rp.fullDensity r.2)) (r.1,o) =
      toOperator (qCoordinates (physicalMomentumPotential ((K D rv) r) D.retainedMass p) o) := by
  let f := rp.fullDensity
  let κ := K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  obtain ⟨C,b,hC,hb,hEnv⟩ := rp.fullUpper
  let A := Real.log (row D.spare r.2 f r.1/sideMass D.spare f r.2)+D.heatField t r.2 r.1 -
    Real.log (HeatEquation.prefactor X 1)
  apply momentum_block_q_of_section _ (log_smooth D ht rp r.2) _ _ _
    (physical_momentum_contDiff (κ r) hc hc' hp) A
  intro y
  have hRow : 0<row D.spare r.2 f r.1 :=
    (row_data D.spare f rp.fullSmooth.continuous rp.fullPos hC hb hEnv r.2 r.1).2
  have hB : 0<sideMass D.spare f r.2 := rp.sideMassPos r.2
  have hNative : f (restore D.spare (r.2,(r.1,y))) =
      row D.spare r.2 f r.1*spareDensity D κ p r y := by
    have h := (div_eq_iff hRow.ne').mp (hr y)
    change f (restore D.spare (r.2,(r.1,y))) =
      spareDensity D κ p r y*row D.spare r.2 f r.1 at h
    exact h.trans (mul_comm _ _)
  change Real.log (f (restore D.spare (r.2,(r.1,y)))/sideMass D.spare f r.2) +
    D.heatField t r.2 r.1-Real.log (stdDensity y) =
      A-physicalMomentumPotential (κ r) D.retainedMass p y+‖y‖^2/2
  rw [hNative]
  have hNoise : 0<physicalNoiseVariance D.retainedMass p :=
    (show 0<1/(2*p) by positivity).trans_le (physical_noise_lower hc hc' hp)
  let M := scaledPrior (κ r) D.retainedMass p
  have hm : Measurable (fun u : X=>absoluteGain D.retainedMass p • u) := by fun_prop
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hP : 0<spareDensity D κ p r y := (gaussian_density_contDiff_pos M hNoise).2 y
  have hStd : stdDensity y=HeatEquation.prefactor X 1*Real.exp (-‖y‖^2/2) := by
    simp [stdDensity,HeatEquation.prefactor]
  have hLog : Real.log (spareDensity D κ p r y) =
      -physicalMomentumPotential (κ r) D.retainedMass p y := by
    unfold spareDensity physicalMomentumPotential GaussianConvolution.smoothedPotential
      HeatEquation.density HeatEquation.prefactor HeatEquation.normalizer HeatEquation.weight
    simp only [Real.sq_sqrt hNoise.le, norm_sub_rev y, neg_neg]
  rw [Real.log_div (mul_pos hRow hP).ne' hB.ne',
    Real.log_mul hRow.ne' hP.ne',hStd,Real.log_mul (by
      unfold HeatEquation.prefactor
      positivity) (Real.exp_pos _).ne',Real.log_exp,hLog]
  unfold A
  rw [Real.log_div hRow.ne' hB.ne']
  ring

theorem section_has_block (D : Inputs d) {E : D.Ambient≃D.Ambient} {p v t : ℝ}
    (rp : D.Factor E p) (rv : D.Factor E v) (hp : 10≤p)
    (hc : 0≤D.retainedMass) (hc' : D.retainedMass≤1/128)
    (ht : t∈Icc (0:ℝ) (1/2)) :
    ∀ᵐ r ∂retained D E,∀ o,
      momentumBlock (momScore (loLog D t rp.fullDensity r.2)) (r.1,o) =
        toOperator (qCoordinates (physicalMomentumPotential ((K D rv) r) D.retainedMass p) o) := by
  filter_upwards [section_density D rp rv hp hc hc'] with r hr
  exact point_block D rp rv hp hc hc' ht r hr

end
end ColdStartV13.V0808MixedT4PhysicalLower
#assert_standard_axioms ColdStartV13.V0808MixedT4PhysicalLower.section_has_block
