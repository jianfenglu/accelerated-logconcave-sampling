import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ComparisonEndpointKernels
import ColdStartV13.ActualMeanSlope

/-! A common Gaussian seed for the whole parameterized physical
endpoint pair, with exact realized finite second moments. -/
namespace ColdStartV13.ComparisonCommonEndpoint
open MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.PhysicalLengthReplay
open ColdStartV13.FixedHistoryKernel ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ActualMeanSlope ColdStartV13.KineticReferencePair ColdStartV13.HeatTail
open scoped ENNReal
noncomputable section

abbrev PrepSeed (p n d : ℕ) := (Phase d×(ℕ→Innovation p n d))×NoiseBlock p (n+1) d

abbrev EndpointSeed (p n d : ℕ) := PrepSeed p n d×Space d

def prepSeedLaw (p n d : ℕ) : Measure (PrepSeed p n d) :=
  (noiseTape p n d).prod (baseLaw p (n+1) d)

instance prepSeedLaw_probability (p n d : ℕ) : IsProbabilityMeasure (prepSeedLaw p n d) := by
  unfold prepSeedLaw; infer_instance

def endpointSeedLaw (p n d : ℕ) : Measure (EndpointSeed p n d) :=
  (prepSeedLaw p n d).prod (stdGaussian (Space d))

instance endpointSeedLaw_probability (p n d : ℕ) : IsProbabilityMeasure (endpointSeedLaw p n d) := by
  unfold endpointSeedLaw; infer_instance

variable {p d : ℕ} {q L : ℝ}

def prepSeedMap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLength j×PrepSeed p n d) : Phase d :=
  paramPreNoise F n j (z.1,(frozenPastReplay F n ξ j (z.1.1,z.2.1),z.2.2))

theorem prepSeedMap_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (prepSeedMap F n ξ j) :=
  (paramPreNoise_measurable F n j).comp (measurable_fst.prodMk
    (((frozenPastReplay_measurable F n ξ j).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem preNoiseKernel_eq_seedMap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (a : HistoryLength j) :
    preNoiseKernel F n ξ j a = (prepSeedLaw p n d).map (fun z => prepSeedMap F n ξ j (a,z)) := by
  rw [preNoiseKernel,parameterMap_apply,phaseInputKernel_apply,pastKernel,frozenKernel_apply]
  let g := fun z : Phase d×(ℕ→Innovation p n d) => frozenPastReplay F n ξ j (a.1,z)
  have hG : Measurable g := (frozenPastReplay_measurable F n ξ j).comp
    (measurable_const.prodMk measurable_id)
  let β := baseLaw p (n+1) d
  let : IsProbabilityMeasure β := baseLaw_probability _ _ _
  let : SFinite β := inferInstance
  have h2 := Measure.map_prod_map (noiseTape p n d) β hG measurable_id
  rw [Measure.map_id] at h2
  have h2m : Measurable (fun b : Phase d×NoiseBlock p (n+1) d => paramPreNoise F n j (a,b)) :=
    (paramPreNoise_measurable F n j).comp (measurable_const.prodMk measurable_id)
  rw [h2,Measure.map_map h2m (hG.prodMap measurable_id)]
  rfl

def endpointSeedMap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLengthVariance j×EndpointSeed p n d) : Phase d :=
  pairAtHistory j (z.1,(prepSeedMap F n ξ j (z.1.1,z.2.1),z.2.2))

theorem endpointSeedMap_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (endpointSeedMap F n ξ j) :=
  (pairAtHistory_measurable j).comp (measurable_fst.prodMk
    (((prepSeedMap_measurable F n ξ j).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))

theorem comparisonEndpointKernel_eq_seedMap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (a : HistoryLengthVariance j) :
    comparisonEndpointKernel F n ξ j a =
      (endpointSeedLaw p n d).map (fun z => endpointSeedMap F n ξ j (a,z)) := by
  rw [comparisonEndpointKernel,parameterMap_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.const_apply,
    preNoiseKernel_eq_seedMap]
  let g := fun z : PrepSeed p n d => prepSeedMap F n ξ j (a.1,z)
  have hG : Measurable g := (prepSeedMap_measurable F n ξ j).comp
    (measurable_const.prodMk measurable_id)
  have h2 := Measure.map_prod_map (prepSeedLaw p n d) (stdGaussian (Space d)) hG measurable_id
  rw [Measure.map_id] at h2
  have h2m : Measurable (fun b : Phase d×Space d => pairAtHistory j (a,b)) :=
    (pairAtHistory_measurable j).comp (measurable_const.prodMk measurable_id)
  rw [h2,Measure.map_map h2m (hG.prodMap measurable_id)]
  rfl

theorem comparisonEndpointKernel_memLp_realized (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (j : ℕ) (h : ℕ→ℝ×ℝ) (u : ℝ) :
    MemLp (fun z => endpointSeedMap F n ξ j (((pastLengths j h,observedLengths h j),u),z))
      2 (endpointSeedLaw p n d) := by
  let a : HistoryLengthVariance j := ((pastLengths j h,observedLengths h j),u)
  have hm : Measurable (fun z => endpointSeedMap F n ξ j (a,z)) :=
    (endpointSeedMap_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).1
  rw [← comparisonEndpointKernel_eq_seedMap F n ξ j a,comparisonEndpointKernel_apply,
    preNoiseKernel_apply_realized]
  have hb : observedLengths h j/2 = length (h j).1 (h j).2 := by
    unfold observedLengths length; ring
  let b := length (h j).1 (h j).2
  let Λ := beforeNoiseLaw (phaseLaw F n ξ h j) (baseLaw p (n+1) d) b
    (frozenImpulse F n (h j).1 (h j).2)
  obtain ⟨hP,hM⟩ := phaseLaw_hasMoment F n ξ h j
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := hP
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F n (h j).1 (h j).2
  let : IsProbabilityMeasure Λ := beforeNoiseLaw_probability _ _ _ hW
  have hmΛ : HasMoment Λ := beforeNoiseLaw_hasMoment hM (baseLaw_exponential p (n+1) d) b hW
  have hpos := (projection_lipschitz (E:=Space d) (Space d)).1.comp
    (projection_lipschitz (E:=Phase d) (Space d)).1
  have hp := (projection_lipschitz (E:=Space d) (Space d)).2.comp
    (projection_lipschitz (E:=Phase d) (Space d)).1
  have hg := (projection_lipschitz (E:=Phase d) (Space d)).2
  have hz := hpos.add (smul_lipschitz hg (Real.sqrt (u+b^2)))
  have hPair := hz.prodMk (hz.sub (smul_lipschitz hp b))
  change MemLp id 2 (endpointLaw Λ (observedLengths h j / 2) u)
  rw [hb]
  exact hasMoment_memLp_two _ (map_lipschitz hPair (prod_hasMoment hmΛ std_hasMoment))

section Reference
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def referenceSeedMap (v : ℝ) (z : E×E) : E := z.1+Real.sqrt v • z.2

theorem referenceSeedMap_measurable : Measurable
    (fun z : ℝ×(E×E) => referenceSeedMap z.1 z.2) := by
  unfold referenceSeedMap; fun_prop

omit [BorelSpace E] in
theorem referenceSeedMap_law (ρ : Measure E) (v : ℝ) :
    (ρ.prod (stdGaussian E)).map (referenceSeedMap v) = heatLaw ρ v := rfl

end Reference
end
end ColdStartV13.ComparisonCommonEndpoint

#assert_standard_axioms ColdStartV13.ComparisonCommonEndpoint.preNoiseKernel_eq_seedMap
#assert_standard_axioms ColdStartV13.ComparisonCommonEndpoint.comparisonEndpointKernel_eq_seedMap
#assert_standard_axioms ColdStartV13.ComparisonCommonEndpoint.comparisonEndpointKernel_memLp_realized
