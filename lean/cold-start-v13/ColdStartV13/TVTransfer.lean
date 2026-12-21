import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Eventwise total variation transfer

Measure-theoretic core of the TV telescope in v13, Section 5,
equation `eq:impl-transfer` and its justification (manuscript lines 921–932).
The convention is the supremum
of absolute differences of event probabilities, with no extra factor.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ColdStartV13.TVTransfer

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Total variation with the probability-distance convention. -/
noncomputable def eventTV (μ ν : Measure α) : ℝ :=
  ⨆ s : {s : Set α // MeasurableSet s}, |μ.real s.1 - ν.real s.1|

private theorem real_apply_le_one (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  calc
    μ.real s ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ s)
    _ = 1 := by simp

private theorem bddAbove_eventDiff (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range (fun s : {s : Set α // MeasurableSet s} =>
      |μ.real s.1 - ν.real s.1|)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s,rfl⟩
  exact abs_le.mpr ⟨by linarith [real_apply_le_one ν s.1, measureReal_nonneg (μ := μ) (s := s.1)],
    by linarith [real_apply_le_one μ s.1, measureReal_nonneg (μ := ν) (s := s.1)]⟩

theorem eventDiff_le_eventTV (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ eventTV μ ν :=
  le_ciSup (bddAbove_eventDiff μ ν) ⟨s, hs⟩

theorem eventTV_le_of_eventDiff_le (μ ν : Measure α) {c : ℝ}
    (h : ∀ s : Set α, MeasurableSet s → |μ.real s - ν.real s| ≤ c) :
    eventTV μ ν ≤ c := by
  let : Nonempty {s : Set α // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun s => h s.1 s.2

@[simp] theorem eventTV_self (μ : Measure α) [IsProbabilityMeasure μ] :
    eventTV μ μ = 0 := by
  refine le_antisymm (eventTV_le_of_eventDiff_le μ μ fun s _ => by simp) ?_
  simpa using eventDiff_le_eventTV μ μ MeasurableSet.empty

theorem eventTV_triangle (μ ν σ : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] :
    eventTV μ σ ≤ eventTV μ ν + eventTV ν σ := by
  apply eventTV_le_of_eventDiff_le μ σ
  intro s hs
  exact (abs_sub_le _ _ _).trans
    (add_le_add (eventDiff_le_eventTV μ ν hs) (eventDiff_le_eventTV ν σ hs))

private theorem integral_bounded_by_eventDiff (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (c : ℝ)
    (hc : ∀ s, MeasurableSet s → |μ.real s - ν.real s| ≤ c) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ c := by
  have hfint (η : Measure α) [IsProbabilityMeasure η] : Integrable f η :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x)
  simp only [(hfint μ).integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall h1),
    (hfint ν).integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall h1)]
  let tail (η : Measure α) (t : ℝ) := η.real {x | t ≤ f x}
  let I := Set.Ioc (0 : ℝ) 1
  have hfin : (volume : Measure ℝ) I ≠ ∞ := by simp [I]
  have htail (η : Measure α) [IsProbabilityMeasure η] : IntegrableOn (tail η) I volume := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using hfin.lt_top⟩
    have hanti : Antitone (tail η) := fun _ _ hab =>
      measureReal_mono (fun _ hx => hab.trans hx)
    exact Integrable.of_bound hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := η))]
        exact real_apply_le_one η {x | t ≤ f x})
  change |(∫ t in I, tail μ t) - ∫ t in I, tail ν t| ≤ c
  rw [← integral_sub (htail μ) (htail ν)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa [I, integral_const, Real.volume_real_Ioc, Real.norm_eq_abs] using
    (setIntegral_mono (s := I) (μ := volume) ((htail μ).sub (htail ν)).norm
      (integrableOn_const hfin)
      (fun t => show ‖tail μ t - tail ν t‖ ≤ c from by
        rw [Real.norm_eq_abs]
        exact hc _ (measurableSet_le measurable_const hf)))

private theorem kernel_event_integrable (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set β} (hs : MeasurableSet s) :
    Integrable (fun x => (κ x).real s) μ :=
  Integrable.of_bound ((κ.measurable_coe hs).ennreal_toReal.aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact real_apply_le_one (κ x) s)

private theorem comp_real_apply (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set β} (hs : MeasurableSet s) :
    (κ ∘ₘ μ).real s = ∫ x, (κ x).real s ∂μ := by
  rw [MeasureTheory.measureReal_def, Measure.bind_apply hs κ.aemeasurable]
  exact (integral_toReal ((κ.measurable_coe hs).aemeasurable)
    (Filter.Eventually.of_forall fun x => (measure_ne_top (κ x) s).lt_top)).symm

/-- A Markov transition contracts the supremum over measurable events. -/
theorem eventTV_comp_le (κ : Kernel α β) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    eventTV (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ eventTV μ ν := by
  apply eventTV_le_of_eventDiff_le
  intro s hs
  rw [comp_real_apply κ μ hs, comp_real_apply κ ν hs]
  exact integral_bounded_by_eventDiff μ ν (fun x => (κ x).real s)
    (κ.measurable_coe hs).ennreal_toReal (fun _ => measureReal_nonneg)
    (fun x => real_apply_le_one (κ x) s) _
    (fun t ht => eventDiff_le_eventTV μ ν ht)

/-- A measurable deterministic readout, such as unnormalization, also
contracts eventwise TV. -/
theorem eventTV_map_le (f : α → β) (hf : Measurable f)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    eventTV (μ.map f) (ν.map f) ≤ eventTV μ ν := by
  simpa only [Measure.deterministic_comp_eq_map hf] using
    eventTV_comp_le (Kernel.deterministic f hf) μ ν

/-- Perturbing a Markov transition costs the mean of its conditional TV error
under the input measure, with no measurability needed for the TV supremum itself. -/
theorem eventTV_comp_pair_le (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure α) [IsProbabilityMeasure μ] (e : α → ℝ) (he : Integrable e μ)
    (h : ∀ᵐ x ∂μ, eventTV (κ x) (η x) ≤ e x) :
    eventTV (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∫ x, e x ∂μ := by
  apply eventTV_le_of_eventDiff_le
  intro s hs
  rw [comp_real_apply κ μ hs, comp_real_apply η μ hs,
    ← integral_sub (kernel_event_integrable κ μ hs) (kernel_event_integrable η μ hs)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((kernel_event_integrable κ μ hs).sub (kernel_event_integrable η μ hs)).norm he ?_)
  filter_upwards [h] with x hx
  change ‖(κ x).real s - (η x).real s‖ ≤ e x
  rw [Real.norm_eq_abs]
  exact (eventDiff_le_eventTV (κ x) (η x) hs).trans hx

/-- Mixing conditional laws over a probability distribution on histories
costs at most the mean of their TV bounds to a common reference law. -/
theorem eventTV_mix_const_le (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (e : α → ℝ) (he : Integrable e μ) (h : ∀ᵐ x ∂μ, eventTV (κ x) ν ≤ e x) :
    eventTV (κ ∘ₘ μ) ν ≤ ∫ x, e x ∂μ := by
  simpa only [Measure.const_comp, measure_univ, one_smul, Kernel.const_apply] using
    eventTV_comp_pair_le κ (Kernel.const α ν) μ e he
      (by simpa only [Kernel.const_apply] using h)

/-- Finite-horizon comparison-first telescope. At step `j` the local error
is integrated under the comparison law `ν j`, not the implementation law. -/
theorem eventTV_telescope (ρ ν : ℕ → Measure α)
    [∀ j, IsProbabilityMeasure (ρ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (A K : ℕ → Kernel α α) [∀ j, IsMarkovKernel (A j)] [∀ j, IsMarkovKernel (K j)]
    (err : ℕ → α → ℝ) (n : ℕ)
    (hρ : ∀ j < n, ρ (j + 1) = A j ∘ₘ ρ j)
    (hν : ∀ j < n, ν (j + 1) = K j ∘ₘ ν j)
    (he : ∀ j < n, Integrable (err j) (ν j))
    (h : ∀ j < n, ∀ᵐ x ∂(ν j), eventTV (A j x) (K j x) ≤ err j x) :
    eventTV (ρ n) (ν n) ≤ eventTV (ρ 0) (ν 0) +
      ∑ j ∈ Finset.range n, ∫ x, err j x ∂(ν j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have ih' := ih
      (fun j hj => hρ j (hj.trans hlt)) (fun j hj => hν j (hj.trans hlt))
      (fun j hj => he j (hj.trans hlt)) (fun j hj => h j (hj.trans hlt))
    rw [hρ n hlt, hν n hlt, Finset.sum_range_succ, ← add_assoc]
    have hs := eventTV_triangle (A n ∘ₘ (ρ n)) (A n ∘ₘ (ν n)) (K n ∘ₘ (ν n))
    exact hs.trans (add_le_add ((eventTV_comp_le (A n) _ _).trans ih')
      (eventTV_comp_pair_le (A n) (K n) _ _ (he n hlt) (h n hlt)))

/-- Terminal readout: propagate the final comparison error, then pay the
difference of the actual and ideal decoders only at equilibrium. -/
theorem eventTV_decode_le (A D : Kernel α β) [IsMarkovKernel A] [IsMarkovKernel D]
    (ρ ν μ : Measure α) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (e : α → ℝ) (he : Integrable e μ)
    (h : ∀ᵐ x ∂μ, eventTV (A x) (D x) ≤ e x) :
    eventTV (A ∘ₘ ρ) (D ∘ₘ μ) ≤ eventTV ρ ν + eventTV ν μ + ∫ x, e x ∂μ := by
  calc
    eventTV (A ∘ₘ ρ) (D ∘ₘ μ) ≤
        eventTV (A ∘ₘ ρ) (A ∘ₘ μ) + eventTV (A ∘ₘ μ) (D ∘ₘ μ) :=
      eventTV_triangle _ _ _
    _ ≤ eventTV ρ μ + ∫ x, e x ∂μ := add_le_add
      (eventTV_comp_le A ρ μ) (eventTV_comp_pair_le A D μ e he h)
    _ ≤ _ := add_le_add (eventTV_triangle ρ ν μ) le_rfl

/-- Comparison law at time `n` plus the accumulated local errors gives
the end-to-end bound when the two chains share their starting law.
The implementation-specific bounds for the integrals are separate. -/
theorem eventTV_transfer (ρ ν : ℕ → Measure α)
    [∀ j, IsProbabilityMeasure (ρ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (A K : ℕ → Kernel α α) [∀ j, IsMarkovKernel (A j)] [∀ j, IsMarkovKernel (K j)]
    (U D : Kernel α β) [IsMarkovKernel U] [IsMarkovKernel D]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (err : ℕ → α → ℝ) (e : α → ℝ) (n : ℕ)
    (hinit : ρ 0 = ν 0)
    (hρ : ∀ j < n, ρ (j + 1) = A j ∘ₘ ρ j)
    (hν : ∀ j < n, ν (j + 1) = K j ∘ₘ ν j)
    (he : ∀ j < n, Integrable (err j) (ν j))
    (h : ∀ j < n, ∀ᵐ x ∂(ν j), eventTV (A j x) (K j x) ≤ err j x)
    (hde : Integrable e μ) (hd : ∀ᵐ x ∂μ, eventTV (U x) (D x) ≤ e x) :
    eventTV (U ∘ₘ ρ n) (D ∘ₘ μ) ≤ eventTV (ν n) μ +
      (∑ j ∈ Finset.range n, ∫ x, err j x ∂(ν j)) + ∫ x, e x ∂μ := by
  have ht := eventTV_telescope ρ ν A K err n hρ hν he h
  rw [hinit, eventTV_self, zero_add] at ht
  have hb := eventTV_decode_le U D (ρ n) (ν n) μ e hde hd
  linarith

end ColdStartV13.TVTransfer

