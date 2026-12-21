import ColdStartV13.V0903SeedSuccessorIntegral
import ColdStartV13.V0903QuantitativeRefresh
import ColdStartV13.V0903QuantitativeRefreshLengths
import ColdStartV13.V0106SourceHeat
import ColdStartV13.V0106PhysicalHeatTarget
import ColdStartV13.StandardAxiomAudit

/-! Consume genuine native seed/positive-prefix heat production. All measures
below are the scheduled original law, without resampling its past. -/
namespace ColdStartV13.V0903OriginalOutputIntegral
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open VisitImpulseNativeRootAvLog (ref)
open GibbsCurvature KineticUnitReference V0903QuantitativeRefreshLengths KineticLengthHistoryLaw
open RandomLengthDisintegration KineticActualHistoryAveraging KineticCanonicalFisherHistory
open V0106NativeSourceEntropy (prior_probability physical_heat_target)
open ModerateInitializationEntropy ModerateInitializationMoments ComparisonEntropySchedule
open scoped ENNReal NNReal
noncomputable section
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
-- Verbatim original precision-range proof from VisitMeanForceManuscriptPressure.
section
variable {d : ℕ}
private theorem parameter_range (C : Data d) :
    0<Precision.ξ C.A C.k C.κ ∧ Precision.ξ C.A C.k C.κ≤1/2 := by
  have hk : 1≤C.k := (by decide : 1≤16).trans C.k16
  have hκ : 0≤C.κ := zero_le_one.trans C.hk
  have hm : 0<Precision.m C.A C.k C.κ := Precision.m_pos hk hκ
  have hm₁ : Precision.m C.A C.k C.κ≤1 := by
    unfold Precision.m
    exact (div_le_one (add_pos_of_nonneg_of_pos hκ C.pars.1)).mpr (le_add_of_nonneg_left hκ)
  have hs : Real.sqrt (Precision.m C.A C.k C.κ)≤1 := Real.sqrt_le_one.mpr hm₁
  constructor
  · exact mul_pos (by norm_num) (Real.sqrt_pos.2 hm)
  · calc
      Precision.ξ C.A C.k C.κ≤(1/32:ℝ)*1 := mul_le_mul_of_nonneg_left hs (by norm_num)
      _≤1/2 := by norm_num
end
variable {d:ℕ}[Nontrivial (Space d)]

theorem actual (D:Data d)(n:ℕ)(hist:ℕ→ℝ×ℝ)(j:ℕ):
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let ξ:=Precision.ξ D.A D.k D.κ
    let W:=scaledPotential D.U D.a
    let V:=J W
    let a:=fun s:ℝ=>(pastLengths j hist,s)
    let k:=fun s=>appendScalar j (a s)
    let A:=fun s=>preNoiseEntropy D.frame n ξ (ref D) j (a s)
    let H:=fun s=>(sourcePhaseEntropy D.frame n ξ (j+1) (gibbs V) (k s)).toReal
    let N:=fun s=>V0903QuantitativeRefresh.after D n ξ (j+1) (k s)
    let G:=(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,H s ∂lengthScalarLaw)
    (∫⁻s,A s ∂lengthScalarLaw)≠⊤ → Integrable N lengthScalarLaw ∧
    -(65536*G+33/2*(∫s,H s ∂lengthScalarLaw))≤(∫s,N s ∂lengthScalarLaw) :=by
  intro ξ W V a k A H N G af
  let : IsProbabilityMeasure (ref D):=prior_probability D
  have hξ:0<ξ:=(parameter_range D).1
  have hL:1≤(D.L:ℝ):=by exact_mod_cast D.pars.2.2
  have hm:Measurable k:=(appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hs:∀ᵐ s ∂lengthScalarLaw,∀i,k s i∈Ico (1/32:ℝ) (1/16):=by
    filter_upwards [fresh_scalar_supported] with s has i
    induction i using Fin.lastCases with
    | last => simpa only [k,a,appendScalar,Fin.snoc_last] using has
    | cast i =>
      simpa only [k,a,appendScalar,Fin.snoc_castSucc,pastLengths,PhysicalLengthReplay.observedLengths] using
        KineticSourceClockSelector.sampleLength_mem_Ico (hist i).1 (hist i).2
  let R:=fun s=>sourceRegularizer D.frame n ξ V (1/32) (j+1) (k s)
  obtain ⟨iR,iH,rG⟩:=V0106SourceHeat.averaged D n hξ.le hist j af
  have hW:Continuous W:=D.hU.continuous.comp (continuous_id.const_smul (sqrt D.a))
  have hi:Integrable (fun x=>exp (-W x)) volume:=scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode)
  have hsW:=ColdStartV13.V13PosteriorForce.scaled_strongConvexOn D.pars.1.le D.hsc
  obtain ⟨cV,hIV,_,lV,_,_⟩:=actual_unit_reference hW hi
    (mul_pos D.pars.1 (inv_pos.mpr (zero_lt_one.trans_le D.hk))) hsW
  let : IsProbabilityMeasure (gibbs V):=gibbs_probability hIV
  have lG:LipschitzWith 1 (gradient V):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
    change ‖(InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ V x)-
      (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ V y)‖≤_
    rw [←map_sub,(InnerProductSpace.toDual ℝ (Space d)).symm.norm_map]
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using lV.dist_le_mul x y
  have hf:=hs.mono (fun s h=>VisitSharpPhysicalHistory.positive_history_finite D.frame n hξ
    (ref D) (physical_heat_target D) j (k s) h)
  obtain ⟨intN,low⟩:=V0903SeedSuccessorIntegral.averaged D.frame n hξ.le hL cV lG k hm
    lengthScalarLaw hs hf iR iH
  change Integrable N lengthScalarLaw at intN
  change -(65536*(∫s,R s ∂lengthScalarLaw)+33/2*(∫s,H s ∂lengthScalarLaw))≤∫s,N s ∂lengthScalarLaw at low
  change (∫s,R s ∂lengthScalarLaw)≤G at rG
  exact ⟨intN,by linarith only [low,rG]⟩

/-- At the seed as well, the original dissipated heat G is nonnegative. -/
theorem gap_nonnegative (D:Data d)(n:ℕ)(hist:ℕ→ℝ×ℝ)(j:ℕ):
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let ξ:=Precision.ξ D.A D.k D.κ
    let V:=J (scaledPotential D.U D.a)
    let a:=fun s:ℝ=>(pastLengths j hist,s)
    let k:=fun s=>appendScalar j (a s)
    let A:=fun s=>preNoiseEntropy D.frame n ξ (ref D) j (a s)
    let H:=fun s=>(sourcePhaseEntropy D.frame n ξ (j+1) (gibbs V) (k s)).toReal
    (∫⁻s,A s ∂lengthScalarLaw)≠⊤ →
    0≤(∫s,(A s).toReal ∂lengthScalarLaw)-(∫s,H s ∂lengthScalarLaw):=by
  intro ξ V a k A H af
  let : IsProbabilityMeasure (ref D):=prior_probability D
  have hξ:0≤ξ:=(parameter_range D).1.le
  have hAM : Measurable A := (preNoiseEntropy_measurable D.frame n ξ (ref D) j).comp
    (measurable_const.prodMk measurable_id)
  let R:=fun s=>sourceRegularizer D.frame n ξ V (1/32) (j+1) (k s)
  obtain ⟨_,_,pay⟩:=V0106SourceHeat.averaged D n hξ hist j af
  have nn : ∀ᵐ s ∂lengthScalarLaw,0≤R s:=by
    filter_upwards [fresh_scalar_supported,ae_lt_top hAM af] with s hs hf
    exact (V0106SourceHeat.retained D n hξ hist j hs hf).2.1
  exact (integral_nonneg_of_ae nn).trans pay
end
end ColdStartV13.V0903OriginalOutputIntegral
#assert_standard_axioms ColdStartV13.V0903OriginalOutputIntegral.actual
#print axioms ColdStartV13.V0903OriginalOutputIntegral.actual

#assert_standard_axioms ColdStartV13.V0903OriginalOutputIntegral.gap_nonnegative
