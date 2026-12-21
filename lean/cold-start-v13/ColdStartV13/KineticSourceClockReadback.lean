import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.RandomLengthDisintegration
import ColdStartV13.ActualMeanSlope
import ColdStartV13.StandardAxiomAudit

/-! The original scalar-parameter support and source clock pushforward.
The analytic near-optimal selector is not needed for these data identities. -/
namespace ColdStartV13.KineticSourceClockSelector
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.VisitOuterArithmetic
open ColdStartV13.HeatTail ColdStartV13.KineticVarianceCurrent
open ColdStartV13.ActualMeanSlope ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

abbrev ClockParameter (j : ℕ) := (Fin j→ℝ) × ℝ
abbrev ClockSeed (p n d : ℕ) := (Phase d×(ℕ→Innovation p n d)) × Space d

def supportedClocks (j : ℕ) : Set (ClockParameter j) :=
  {a | (∀ i : Fin j, a.1 i ∈ Ico (1/32 : ℝ) (1/16)) ∧ 0 ≤ a.2}

theorem supportedClocks_measurable (j : ℕ) : MeasurableSet (supportedClocks j) := by
  have hs : {a : ClockParameter j | ∀ i : Fin j, a.1 i ∈ Ico (1/32 : ℝ) (1/16)} =
      ⋂ (i : Fin j), ((fun a : ClockParameter j => a.1 i) ⁻¹' Ico (1/32 : ℝ) (1/16)) := by
    ext a
    simp
  unfold supportedClocks
  change MeasurableSet ({a : ClockParameter j | ∀ i : Fin j, a.1 i ∈ Ico (1/32 : ℝ) (1/16)} ∩
    {a | 0 ≤ a.2})
  rw [hs]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun i => ((measurable_pi_apply i).comp measurable_fst) measurableSet_Ico)
  · exact measurable_snd measurableSet_Ici

theorem supported_realized (j : ℕ) (h : ℕ→ℝ×ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (pastLengths j h,v) ∈ supportedClocks j :=
  ⟨fun i => sampleLength_mem_Ico (h i).1 (h i).2,hv⟩

theorem supportedClocks_realize_prefix (j : ℕ) {a : ClockParameter j}
    (ha : a ∈ supportedClocks j) :
    ∃ h : ℕ→ℝ×ℝ, pastLengths j h = a.1 := by
  classical
  let g : ∀ i : Fin j, ℝ × ℝ := fun i => Classical.choose (exists_sampleLength_eq (ha.1 i))
  let h : ℕ→ℝ×ℝ := fun i => if hi : i<j then g ⟨i,hi⟩ else (0,0)
  refine ⟨h,?_⟩
  funext i
  change sampleLength (1/16) (h i).1 (h i).2 = a.1 i
  rw [show h i = g i from dite_eq_left i.isLt]
  exact Classical.choose_spec (exists_sampleLength_eq (ha.1 i))

variable {p d : ℕ} {q L : ℝ}

def clockSeedLaw (p n d : ℕ) : Measure (ClockSeed p n d) :=
  (noiseTape p n d).prod (stdGaussian (Space d))

instance clockSeedLaw_probability (p n d : ℕ) :
    IsProbabilityMeasure (clockSeedLaw p n d) := by
  unfold clockSeedLaw
  infer_instance

def clockSeedMap (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : ClockParameter j×ClockSeed p n d) : Space d :=
  (frozenPastReplay F n ξ j (z.1.1,z.2.1)).1+Real.sqrt z.1.2 • z.2.2

theorem clockSeedMap_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (clockSeedMap F n ξ j) := by
  have hL := (frozenPastReplay_measurable F n ξ j).comp (measurable_fst.fst.prodMk measurable_snd.fst :
    Measurable (fun z : ClockParameter j×ClockSeed p n d => (z.1.1,z.2.1)))
  exact (measurable_fst.comp hL).add ((Real.continuous_sqrt.measurable.comp measurable_fst.snd).smul measurable_snd.snd)

theorem clockSeedMap_law (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) (v : ℝ) :
    (clockSeedLaw p n d).map (fun a => clockSeedMap F n ξ j ((pastLengths j h,v),a)) =
      heatLaw (phaseLaw F n ξ h j).fst v := by
  let R := fun z : Phase d×(ℕ→Innovation p n d) => frozenPastReplay F n ξ j (pastLengths j h,z)
  have hR : Measurable R := (frozenPastReplay_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  have hM : (noiseTape p n d).map R = phaseLaw F n ξ h j := by
    rw [← pastKernel_eq_frozenPhase F n ξ j h,pastKernel,ColdStartV13.FixedHistoryKernel.frozenKernel_apply]
  have hH := observe_map_heat (noiseTape p n d) (measurable_fst.comp hR) v
  rw [← Measure.map_map measurable_fst hR,hM] at hH
  exact hH

theorem clockSeedMap_memLp_realized (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) (v : ℝ) :
    MemLp (fun a => clockSeedMap F n ξ j ((pastLengths j h,v),a)) 2 (clockSeedLaw p n d) := by
  have hf : Measurable (fun a => clockSeedMap F n ξ j ((pastLengths j h,v),a)) := (clockSeedMap_measurable F n ξ j).comp
    (measurable_const.prodMk (measurable_id (α:=ClockSeed p n d)))
  apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable hf.aemeasurable).1
  rw [clockSeedMap_law]
  let μ := phaseLaw F n ξ h j
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F n ξ h j).1
  let : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hPos := (projection_lipschitz (E:=Space d) (Space d)).1
  have hQ : HasMoment (μ.map Prod.fst) := map_lipschitz hPos (phaseLaw_hasMoment F n ξ h j).2
  have hObs := hPos.add (smul_lipschitz (projection_lipschitz (E:=Space d) (Space d)).2 (Real.sqrt v))
  exact hasMoment_memLp_two _ (map_lipschitz hObs (prod_hasMoment hQ std_hasMoment))

end
end ColdStartV13.KineticSourceClockSelector

#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.supportedClocks_realize_prefix
#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.clockSeedMap_law
#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.clockSeedMap_memLp_realized
