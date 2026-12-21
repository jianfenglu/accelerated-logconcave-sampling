import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ComparisonUniformGrowth
import ColdStartV13.ComparisonSlopeAverage
import ColdStartV13.ActualMeanSlope
import ColdStartV13.VisitGaussianDirection

/-! Finite-time mixed-history moment checks with the actual Gaussian
noise tape. This closes integrability across a random length or
variance selection without any inverse-length moment assumption. -/
namespace ColdStartV13.ComparisonMixedMoment
open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.ComparisonUniformGrowth ColdStartV13.ComparisonSlopeAverage
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonSlopeKernel
open ColdStartV13.PhysicalLengthReplay ColdStartV13.RandomLengthDisintegration
open ColdStartV13.InfiniteTapeReplay ColdStartV13.FixedHistoryKernel
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ActualMeanSlope ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.ScoreAlgebra ColdStartV13.VisitGaussianDirection
open scoped ENNReal BigOperators
noncomputable section

variable {p n d : ℕ} {q L : ℝ}

abbrev PhysicalTape (p n d : ℕ) := Phase d×(ℕ→Innovation p n d)

def normEnvelope (j : ℕ) (t : PhysicalTape p n d) : ℝ :=
  1+‖t.1‖+∑ i ∈ Finset.range j, ‖t.2 i‖

theorem normEnvelope_one_le (j : ℕ) (t : PhysicalTape p n d) : 1 ≤ normEnvelope j t := by
  unfold normEnvelope
  have hs : 0 ≤ ∑ i ∈ Finset.range j, ‖t.2 i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith [norm_nonneg t.1]

theorem normEnvelope_succ (j : ℕ) (t : PhysicalTape p n d) :
    normEnvelope (j+1) t = normEnvelope j t + ‖t.2 j‖ := by
  simp only [normEnvelope,Finset.sum_range_succ,add_assoc]

theorem replay_uniform_growth (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℕ→ℝ), (∀ i<j, h i ∈ Icc (0:ℝ) (1/16)) →
      ∀ t : PhysicalTape p n d, ‖phaseReplay F n ξ j (h,t)‖ ≤ C*normEnvelope j t := by
  obtain ⟨K,hK,hStep⟩ := physical_uniform_growth F n ξ
  induction j with
  | zero =>
    refine ⟨1,zero_le_one,fun h _ t => ?_⟩
    change ‖t.1‖ ≤ 1*normEnvelope 0 t
    simp only [normEnvelope,Finset.range_zero,Finset.sum_empty,add_zero,one_mul]
    linarith
  | succ j ih =>
    obtain ⟨C,hC,hBound⟩ := ih
    refine ⟨K*(1+C),by positivity,fun h hH t => ?_⟩
    have hI := hBound h (fun i hi => hH i (by omega)) t
    have hs := hStep (h j) (hH j (by omega)) (phaseReplay F n ξ j (h,t),t.2 j)
    change ‖physicalAtLength F n ξ (h j,phaseReplay F n ξ j (h,t),t.2 j)‖ ≤ _
    refine hs.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    have hMax :
        ‖(phaseReplay F n ξ j (h,t),t.2 j)‖ ≤ C*normEnvelope j t+‖t.2 j‖ := by
      change max ‖phaseReplay F n ξ j (h,t)‖ ‖t.2 j‖ ≤ _
      exact max_le (hI.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg hC ((normEnvelope_one_le j t).trans' zero_le_one)))
    rw [normEnvelope_succ]
    have hT := normEnvelope_one_le j t
    nlinarith only [hMax,hT,mul_nonneg hC (norm_nonneg (t.2 j))]

theorem normEnvelope_memLp (p n d j : ℕ) :
    MemLp (normEnvelope (p:=p) (n:=n) (d:=d) j) 2 (noiseTape p n d) := by
  have hs : HasMoment (seedLaw d) := prod_hasMoment std_hasMoment std_hasMoment
  have hi : HasMoment (innovationLaw p n d) := prod_hasMoment (baseLaw_exponential p (n+1) d) hs
  have hSeed := (hasMoment_memLp_two (seedLaw d) hs).comp_fst
    (Measure.infinitePi fun _ : ℕ => innovationLaw p n d)
  have hTime (i : ℕ) : MemLp (fun t : ℕ→Innovation p n d => t i) 2
      (Measure.infinitePi (fun _ : ℕ => innovationLaw p n d)) := by
    have h := hasMoment_memLp_two (innovationLaw p n d) hi
    have h' : MemLp (id : Innovation p n d→Innovation p n d) 2
        ((Measure.infinitePi fun _ : ℕ => innovationLaw p n d).map (fun t => t i)) := by
      rw [Measure.infinitePi_map_eval]; exact h
    exact h'.comp_of_map (measurable_pi_apply i).aemeasurable
  have hSum : MemLp (fun t : PhysicalTape p n d => ∑ i ∈ Finset.range j, ‖t.2 i‖) 2
      (noiseTape p n d) :=
    memLp_finsetSum _ (fun i _ => ((hTime i).comp_snd (seedLaw d)).norm)
  exact (memLp_const (1:ℝ) |>.add hSeed.norm).add hSum

abbrev ExtendedTape (p n d : ℕ) := PhysicalTape p n d×NoiseBlock p (n+1) d

def extendedTapeLaw (p n d : ℕ) : Measure (ExtendedTape p n d) :=
  (noiseTape p n d).prod (baseLaw p (n+1) d)

instance extendedTapeLaw_probability (p n d : ℕ) : IsProbabilityMeasure (extendedTapeLaw p n d) := by
  unfold extendedTapeLaw; infer_instance

def replaySlope (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLength j×ExtendedTape p n d) : Space d×Space d :=
  slopeAtHistory F n j (z.1,(frozenPastReplay F n ξ j (z.1.1,z.2.1),z.2.2))

theorem replaySlope_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (replaySlope F n ξ j) :=
  (slopeAtHistory_measurable F n j).comp (measurable_fst.prodMk
    (((frozenPastReplay_measurable F n ξ j).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem historySlopeKernel_eq_frozen (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) :
    historySlopeKernel F n ξ j = frozenKernel (extendedTapeLaw p n d)
      (replaySlope F n ξ j) (replaySlope_measurable F n ξ j) := by
  ext a s hs
  rw [historySlopeKernel,parameterMap_apply,phaseInputKernel_apply,pastKernel,
    frozenKernel_apply,frozenKernel_apply]
  let g := fun z : PhysicalTape p n d => frozenPastReplay F n ξ j (a.1,z)
  have hG : Measurable g := (frozenPastReplay_measurable F n ξ j).comp
    (measurable_const.prodMk measurable_id)
  let β := baseLaw p (n+1) d
  let : IsProbabilityMeasure β := baseLaw_probability _ _ _
  let : SFinite β := inferInstance
  have h2 := Measure.map_prod_map (noiseTape p n d) β hG measurable_id
  rw [Measure.map_id] at h2
  have h2m : Measurable (fun b : Phase d×NoiseBlock p (n+1) d => slopeAtHistory F n j (a,b)) :=
    (slopeAtHistory_measurable F n j).comp (measurable_const.prodMk measurable_id)
  rw [h2,Measure.map_map h2m (hG.prodMap measurable_id)]
  rfl

def supportedLengths {j : ℕ} (a : HistoryLength j) : Prop :=
  a.2 ∈ Icc (0:ℝ) (1/16) ∧ ∀ i : Fin j, a.1 i ∈ Icc (0:ℝ) (1/16)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem mixed_historySlope_moments (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (η : Measure (HistoryLength j)) [IsProbabilityMeasure η]
    (hSupport : ∀ᵐ a ∂η, supportedLengths a) :
    MemLp (fun z : HistoryLength j×(Space d×Space d) => z.2.1) 2
      (η ⊗ₘ historySlopeKernel F n ξ j) ∧
    MemLp (fun z : HistoryLength j×(Space d×Space d) => z.2.2) 2
      (η ⊗ₘ historySlopeKernel F n ξ j) := by
  let Ω := HistoryLength j×ExtendedTape p n d
  let ν := η.prod (extendedTapeLaw p n d)
  let T : Ω→HistoryLength j×(Space d×Space d) := fun z => (z.1,replaySlope F n ξ j z)
  have hT : Measurable T := measurable_fst.prodMk (replaySlope_measurable F n ξ j)
  have hTlaw : η ⊗ₘ historySlopeKernel F n ξ j = ν.map T := by
    rw [historySlopeKernel_eq_frozen]
    exact (jointLaw_eq_compProd η (extendedTapeLaw p n d) _ (replaySlope_measurable F n ξ j)).symm
  have hSupp : ∀ᵐ z ∂ν, supportedLengths z.1 := by
    have hMap : ν.map Prod.fst = η := by rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact ae_of_ae_map measurable_fst.aemeasurable (hMap.symm ▸ hSupport)
  let P : Ω→Phase d := fun z => frozenPastReplay F n ξ j (z.1.1,z.2.1)
  have hp : Measurable P := (frozenPastReplay_measurable F n ξ j).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  obtain ⟨C,hC,hPath⟩ := replay_uniform_growth F n ξ j
  have hE0 : MemLp (fun z : ExtendedTape p n d => normEnvelope j z.1) 2 (extendedTapeLaw p n d) :=
    (normEnvelope_memLp p n d j).comp_fst (baseLaw p (n+1) d)
  have hE1 := hE0.comp_snd η
  have hP : MemLp P 2 ν := by
    refine (hE1.const_mul C).mono' hp.aestronglyMeasurable ?_
    filter_upwards [hSupp] with z hz
    have hL (i : ℕ) (hi : i<j) : completePast j z.1.1 i ∈ Icc (0:ℝ) (1/16) := by
      rw [completePast,dite_eq_left hi]; exact hz.2 ⟨i,hi⟩
    have h := hPath (completePast j z.1.1) hL z.2.1
    exact h
  obtain ⟨K,hK,hRaw⟩ := scaledDefect_uniform_growth F n
  have hB0 : MemLp (Prod.snd : ExtendedTape p n d→NoiseBlock p (n+1) d) 2 (extendedTapeLaw p n d) :=
    (hasMoment_memLp_two (baseLaw p (n+1) d)
      (baseLaw_exponential p (n+1) d)).comp_snd (noiseTape p n d)
  have hBase := hB0.comp_snd η
  have hSum := ((memLp_const (1:ℝ) |>.add hP.norm).add hBase.norm).const_mul K
  have hForce : MemLp (fun z : Ω => (replaySlope F n ξ j z).2) 2 ν := by
    refine hSum.mono' ((measurable_snd.comp (replaySlope_measurable F n ξ j)).aestronglyMeasurable) ?_
    filter_upwards [hSupp] with z hz
    have hx : ‖(P z,z.2.2)‖ ≤ ‖P z‖+‖z.2.2‖ := by
      change max ‖P z‖ ‖z.2.2‖ ≤ _
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    change ‖rawRead F n (projectedAt z.1.2 (P z,z.2.2))‖ ≤ K*((1+‖P z‖)+‖z.2.2‖)
    exact (hRaw z.1.2 hz.1 _).trans (mul_le_mul_of_nonneg_left (by linarith only [hx]) hK)
  have hPos : MemLp (fun z : Ω => (replaySlope F n ξ j z).1) 2 ν := by
    refine hP.norm.mono' ((measurable_fst.comp (replaySlope_measurable F n ξ j)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      exact le_max_left _ _
  rw [hTlaw]
  exact ⟨(memLp_map_measure_iff (measurable_fst.comp measurable_snd).aestronglyMeasurable hT.aemeasurable).2 hPos,
    (memLp_map_measure_iff (measurable_snd.comp measurable_snd).aestronglyMeasurable hT.aemeasurable).2 hForce⟩

def lengthParameters (j : ℕ) (h : ℕ→ℝ×ℝ) : HistoryLength j :=
  (pastLengths j h,observedLengths h j)

theorem lengthParameters_measurable (j : ℕ) : Measurable (lengthParameters j) :=
  (pastLengths_measurable j).prodMk
    ((show Measurable (fun z : ℝ×ℝ => ColdStartV13.VisitOuterArithmetic.sampleLength (1/16) z.1 z.2)
      from by unfold ColdStartV13.VisitOuterArithmetic.sampleLength; fun_prop).comp
      (measurable_pi_apply j))

def lengthParametersLaw (j : ℕ) : Measure (HistoryLength j) := lengthPairTape.map (lengthParameters j)

instance lengthParametersLaw_probability (j : ℕ) : IsProbabilityMeasure (lengthParametersLaw j) :=
  (Measure.isProbabilityMeasure_map_iff (lengthParameters_measurable j).aemeasurable).2 inferInstance

theorem lengthParameters_supported (j : ℕ) : ∀ᵐ a ∂lengthParametersLaw j, supportedLengths a := by
  have hm : MeasurableSet {a : HistoryLength j | supportedLengths a} := by
    have hs (i : Fin j) : MeasurableSet {a : HistoryLength j | a.1 i ∈ Icc (0:ℝ) (1/16)} :=
      ((show Measurable (fun u : Fin j→ℝ => u i) from measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : HistoryLength j→(Fin j→ℝ)))) isClosed_Icc.measurableSet
    have he : {a : HistoryLength j | supportedLengths a} =
        {a | a.2 ∈ Icc (0:ℝ) (1/16)} ∩ ⋂ i : Fin j, {a | a.1 i ∈ Icc (0:ℝ) (1/16)} := by
      ext a
      simp only [supportedLengths,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    rw [he]
    exact (measurable_snd isClosed_Icc.measurableSet).inter (MeasurableSet.iInter hs)
  unfold lengthParametersLaw
  apply (ae_map_iff (lengthParameters_measurable j).aemeasurable hm).2
  exact Eventually.of_forall fun h => ⟨sampleLength_small (h j).1 (h j).2,
    fun i => sampleLength_small (h i).1 (h i).2⟩

theorem actual_mixed_forceGap_integrable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V) {m : ℝ} {C : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    Integrable (historyForceGap F n ξ j V)
      (lengthParametersLaw j ⊗ₘ (historySlopeKernel F n ξ j).fst) := by
  obtain ⟨hX,hG⟩ :=
    mixed_historySlope_moments F n ξ j (lengthParametersLaw j) (lengthParameters_supported j)
  exact mixed_historyForceGap_integrable F n ξ j (lengthParametersLaw j) hX hG hV hm hSC hLip

end
end ColdStartV13.ComparisonMixedMoment

#assert_standard_axioms ColdStartV13.ComparisonMixedMoment.replay_uniform_growth
#print axioms ColdStartV13.ComparisonMixedMoment.replay_uniform_growth
#assert_standard_axioms ColdStartV13.ComparisonMixedMoment.normEnvelope_memLp
#print axioms ColdStartV13.ComparisonMixedMoment.normEnvelope_memLp
#assert_standard_axioms ColdStartV13.ComparisonMixedMoment.actual_mixed_forceGap_integrable
#print axioms ColdStartV13.ComparisonMixedMoment.actual_mixed_forceGap_integrable
