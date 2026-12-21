import ColdStartV13.KineticSourceClockReadback
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticSourcePhaseClock
import ColdStartV13.KineticJointCurrent

/-! Stage-consistent transport plans and measurable current for the
actual physical history. -/
namespace ColdStartV13.KineticSourceClockFamily
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.KineticSourceClockSelector
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticVariancePlan
open ColdStartV13.TransportFromLSI ColdStartV13.HeatTail ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticReferencePair ColdStartV13.KineticJointCurrent
open scoped ProbabilityTheory MeasureTheory ENNReal
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def specializeClock (j : ℕ) (C : Kernel (ClockParameter j×Space d) (Space d))
    (k : Fin j→ℝ) : Kernel (ℝ×Space d) (Space d) :=
  C.comap (fun z => ((k,z.1),z.2))
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

instance specializeClock_markov (j : ℕ) (C : Kernel (ClockParameter j×Space d) (Space d))
    [IsMarkovKernel C] (k : Fin j→ℝ) : IsMarkovKernel (specializeClock j C k) := by
  unfold specializeClock
  infer_instance

abbrev ClockFamily (d : ℕ) := ∀ j : ℕ, Kernel (ClockParameter j×Space d) (Space d)

def phaseClockMeasure (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : ℕ→ℝ×ℝ) (v : ℝ) : Measure (Space d) :=
  heatLaw (phaseLaw F n ξ h j).fst v

def selectedStagePlan (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (C : ClockFamily d)
    (j : ℕ) (h : ℕ→ℝ×ℝ) (v : ℝ) : Measure (Phase d) :=
  phaseClockMeasure F n ξ j h v ⊗ₘ
    (specializeClock j (C j) (pastLengths j h)).comap (fun x => (v,x)) measurable_prodMk_left

/-- Both physical comparison plans arise from the *same* stage family
at their respective history lengths. -/
theorem source_endpoint_plans_identified (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (C : ClockFamily d) (j : ℕ) (h : ℕ→ℝ×ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let b := length (h j).1 (h j).2
    let joint := physicalEndpointLaw (actualShiftedPhase F n ξ h j) b u
    let B := (specializeClock j (C j) (pastLengths j h)).comap
      (fun x => (u+b^2,x)) measurable_prodMk_left
    let Z := (specializeClock (j+1) (C (j+1)) (pastLengths (j+1) h)).comap
      (fun x => (u,x)) measurable_prodMk_left
    joint.snd ⊗ₘ B = selectedStagePlan F n ξ C j h (u+b^2) ∧
      joint.fst ⊗ₘ Z = selectedStagePlan F n ξ C (j+1) h u := by
  dsimp only
  obtain ⟨hz,hb⟩ := actual_endpoint_marginal_clocks F n ξ h j hu
  constructor
  · rw [hb]
    rfl
  · rw [hz]
    rfl

def sourceHistoryClockCurrent (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (C : Kernel (ClockParameter j×Space d) (Space d)) (ell : ℝ) :
    ClockParameter j → ℝ :=
  jointClockCurrent (noiseTape p n d) (fun z => (frozenPastReplay F n ξ j (z.1.1,z.2)).1)
    (fun z => (frozenPastReplay F n ξ j (z.1.1,z.2)).2) Prod.snd C ell

theorem sourceHistoryClockCurrent_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (C : Kernel (ClockParameter j×Space d) (Space d)) [IsMarkovKernel C] (ell : ℝ) :
    Measurable (sourceHistoryClockCurrent F n ξ j C ell) := by
  let R := fun z : ClockParameter j×(Phase d×(ℕ→Innovation p n d)) =>
    frozenPastReplay F n ξ j (z.1.1,z.2)
  have hR : Measurable R := (frozenPastReplay_measurable F n ξ j).comp
    (measurable_fst.fst.prodMk measurable_snd)
  exact jointClockCurrent_measurable _ (measurable_fst.comp hR) (measurable_snd.comp hR)
    measurable_snd C ell

theorem sourceHistoryClockCurrent_eq_frozen (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (C : Kernel (ClockParameter j×Space d) (Space d)) [IsMarkovKernel C]
    (ell : ℝ) (h : ℕ→ℝ×ℝ) (v : ℝ) :
    sourceHistoryClockCurrent F n ξ j C ell (pastLengths j h,v) =
      clockCurrent (phaseLaw F n ξ h j) Prod.fst Prod.snd
        (specializeClock j C (pastLengths j h)) ell v := by
  let μ := noiseTape p n d
  let γ := stdGaussian (Space d)
  let R := fun z : Phase d×(ℕ→Innovation p n d) => frozenPastReplay F n ξ j (pastLengths j h,z)
  have hR : Measurable R := (frozenPastReplay_measurable F n ξ j).comp
    (measurable_const.prodMk measurable_id)
  have hM : μ.map R = phaseLaw F n ξ h j := by
    rw [← pastKernel_eq_frozenPhase F n ξ j h,pastKernel,ColdStartV13.FixedHistoryKernel.frozenKernel_apply]
  let K := C.comap (fun z : Phase d×Space d => ((pastLengths j h,v),
      observe Prod.fst v z))
    (by unfold observe; fun_prop)
  let Φ := fun z : (Phase d×Space d)×Space d =>
    inner ℝ (observe Prod.fst v z.1-z.2) z.1.1.2
  have hΦ : Measurable Φ := by unfold Φ observe; fun_prop
  have hi := hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  have hprod : (μ.map R).prod γ = (μ.prod γ).map (Prod.map R id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ γ hR measurable_id
  have hmap := integral_map ((hR.prodMap measurable_id).aemeasurable (μ:=μ.prod γ))
    hi.aestronglyMeasurable
  change (∫ z, (fun y => ∫ w, Φ (y,w) ∂ K y) (Prod.map R id z) ∂(μ.prod γ))/ell =
    (∫ z, ∫ y, Φ (z,y) ∂ K z ∂((phaseLaw F n ξ h j).prod γ))/ell
  rw [← hM,hprod,hmap]

end
end ColdStartV13.KineticSourceClockFamily

#assert_standard_axioms ColdStartV13.KineticSourceClockFamily.source_endpoint_plans_identified
#assert_standard_axioms ColdStartV13.KineticSourceClockFamily.sourceHistoryClockCurrent_measurable
#assert_standard_axioms ColdStartV13.KineticSourceClockFamily.sourceHistoryClockCurrent_eq_frozen
