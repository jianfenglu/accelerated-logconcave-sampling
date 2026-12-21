import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticSourceClockReadback
import ColdStartV13.KineticJointTransportOn
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.ComparisonCommonEndpoint

/-! One choice of transport transition per stage, jointly in the entire
retained scalar-length prefix and clock variance. The same transition
will be used for both neighboring comparisons. -/
namespace ColdStartV13.KineticSourceClockSelector
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.VisitOuterArithmetic
open ColdStartV13.KineticJointTransportOn ColdStartV13.KineticVariancePlan
open ColdStartV13.TransportFromLSI ColdStartV13.HeatTail
open ColdStartV13.KineticVarianceCurrent ColdStartV13.ComparisonCommonEndpoint
open ColdStartV13.ActualMeanSlope ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

/-- A *single* choice across every actual history of this stage and
every nonnegative variance, not separately chosen comparison plans. -/
theorem exists_source_clock_selector (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (ρ : Measure (Space d)) [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Kernel (ClockParameter j) (Phase d)) (C : Kernel (ClockParameter j×Space d) (Space d)),
      IsMarkovKernel J ∧ IsMarkovKernel C ∧ ∀ (h : ℕ→ℝ×ℝ) (v : ℝ), 0 ≤ v →
      let a := (pastLengths j h,v)
      let p := heatLaw (phaseLaw F n ξ h j).fst v
      let q := heatLaw ρ v
      (J a).fst = p ∧ (J a).snd = q ∧
      p ⊗ₘ C.comap (fun x : Space d => (a,x)) measurable_prodMk_left = J a ∧
      planCost (J a) ≤ primalHalfW2Sq p q+ENNReal.ofReal η := by
  let ν := ρ.prod (stdGaussian (Space d))
  let Y := fun z : ClockParameter j×Phase d => referenceSeedMap z.1.2 z.2
  have hY : Measurable Y := referenceSeedMap_measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hX₂ : ∀ a ∈ supportedClocks j, MemLp (fun s => clockSeedMap F n ξ j (a,s)) 2
      (clockSeedLaw p n d) := by
    intro a ha
    obtain ⟨h,hh⟩ := supportedClocks_realize_prefix j ha
    rw [← show (pastLengths j h,a.2) = a from Prod.ext hh rfl]
    exact clockSeedMap_memLp_realized F n ξ j h a.2
  have hY₂ : ∀ a : ClockParameter j, MemLp (fun s => Y (a,s)) 2 ν := by
    intro a
    have hg : MemLp (id : Space d→Space d) 2 (stdGaussian (Space d)) :=
      hasMoment_memLp_two _ std_hasMoment
    have hmf : ν.map Prod.fst = ρ := by
      dsimp only [ν]
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hms : ν.map Prod.snd = stdGaussian (Space d) := by
      dsimp only [ν]
      rw [Measure.map_snd_prod,measure_univ,one_smul]
    have h₁ : MemLp (Prod.fst : Phase d→Space d) 2 ν :=
      (hmf.symm ▸ hρ).comp_of_map measurable_fst.aemeasurable
    have h₂ : MemLp (Prod.snd : Phase d→Space d) 2 ν :=
      (hms.symm ▸ hg).comp_of_map measurable_snd.aemeasurable
    exact h₁.add (h₂.const_smul (Real.sqrt a.2))
  have hι : ∀ _ : ℕ, StandardBorelSpace (Innovation p n d) :=
    fun _ => StandardBorelSpace.prod
  let : StandardBorelSpace (ℕ→Innovation p n d) :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => Innovation p n d) (fun _ => inferInstance) hι
  obtain ⟨J,C,hJ,hC,h⟩ := exists_joint_near_optimal_on (clockSeedLaw p n d) ν
    (supportedClocks_measurable j) (clockSeedMap_measurable F n ξ j) hY hX₂
    (fun a _ => hY₂ a) hη
  refine ⟨J,C,hJ,hC,fun k v hv => ?_⟩
  have hs := h (pastLengths j k,v) (supported_realized j k hv)
  dsimp only at hs
  rw [clockSeedMap_law] at hs
  have hy : ν.map (fun b => Y ((pastLengths j k,v),b)) = heatLaw ρ v :=
    referenceSeedMap_law ρ v
  rw [hy] at hs
  exact hs

end
end ColdStartV13.KineticSourceClockSelector

#print axioms ColdStartV13.KineticSourceClockSelector.exists_sampleLength_eq
#print axioms ColdStartV13.KineticSourceClockSelector.exists_source_clock_selector

#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.exists_source_clock_selector
