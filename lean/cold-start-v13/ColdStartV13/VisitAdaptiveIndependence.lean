import ColdStartV13.VisitArrayConditioning

/-!
# Adaptive (but law-preserving) subtree returns

The result applies when an output subtree is entered at a comparison
state determined by its parents' noises. Fresh primitive noise is
sampled independently of that state. A law-preserving transformation
may depend on the whole state and the clock inputs, yet its output
does not reveal them. The array-law/measurability induction for the
actual source traversal is separate from this product theorem.
-/
namespace ColdStartV13.VisitAdaptiveIndependence

open MeasureTheory Set

noncomputable section

variable {H A B C D : Type*} [MeasurableSpace H] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- A parameter-dependent measure-preserving map of fresh noise retains
the entire entry state in the joint law and stays independent of it. -/
theorem adaptive_pair_map (μ : Measure H) (ν : Measure A) (ρ : Measure B)
    [SFinite ν] [SFinite ρ]
    (F : H → A → B) (hf : Measurable (Function.uncurry F))
    (hLaw : ∀ᵐ h ∂μ, Measure.map (F h) ν = ρ) :
    Measure.map (fun t : H×A => (t.1,F t.1 t.2)) (μ.prod ν) = μ.prod ρ := by
  have hm : Measurable (fun t : H×A => (t.1,F t.1 t.2)) :=
    measurable_fst.prodMk hf
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with h hl
  have hF : Measurable (F h) := hf.comp measurable_prodMk_left
  have hs' : MeasurableSet (Prod.mk h ⁻¹' s) := measurable_prodMk_left hs
  rw [← hl,Measure.map_apply hF hs']
  rfl

/-- Disjoint future primitive tapes may all be interpreted at the same
already-chosen parent state and clocks. Their fixed conditional laws
remain a genuine independent product rather than merely independent
marginals. Dependent coordinate types accommodate unequal tape sizes. -/
theorem adaptive_child_map {ι : Type*} [Fintype ι] {S T : ι → Type*}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)]
    (μ : Measure H) (ν : ∀ i, Measure (S i)) (ρ : ∀ i, Measure (T i))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (F : ∀ i, H → S i → T i)
    (hf : ∀ i, Measurable (Function.uncurry (F i)))
    (hLaw : ∀ᵐ h ∂μ, ∀ i, Measure.map (F i h) (ν i)=ρ i) :
    Measure.map (fun t : H×(∀ i, S i) => (t.1,fun i => F i t.1 (t.2 i)))
      (μ.prod (Measure.pi ν)) = μ.prod (Measure.pi ρ) := by
  refine adaptive_pair_map μ (Measure.pi ν) (Measure.pi ρ) (fun h t i => F i h (t i)) ?_ ?_
  · apply Measurable.of_eval
    intro i
    exact (hf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  · filter_upwards [hLaw] with h hh
    have hMeas (i) : Measurable (F i h) := (hf i).comp measurable_prodMk_left
    have hSigma (i : ι) : SigmaFinite (Measure.map (F i h) (ν i)) := by rw [hh i]; infer_instance
    rw [Measure.pi_map_pi (fun i => (hMeas i).aemeasurable)]
    simp_rw [hh]

/-- Compose the guarded child-law induction with an adaptive clock.
Child computations can depend on the *original* parent clocks, so the
clock is transformed only after proving the larger joint product. -/
theorem adaptive_clock_and_children {ι : Type*} [Fintype ι] {S T : ι → Type*}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)]
    (μ : Measure H) (γ : Measure A) (ρg : Measure B)
    [SFinite μ] [SFinite γ] [SFinite ρg]
    (ν : ∀ i, Measure (S i)) (ρ : ∀ i, Measure (T i))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (Gstar : H → A → B) (hg : Measurable (Function.uncurry Gstar))
    (hGain : ∀ᵐ h ∂μ, Measure.map (Gstar h) γ=ρg)
    (Cstar : ∀ i, (H×A) → S i → T i)
    (hc : ∀ i, Measurable (Function.uncurry (Cstar i)))
    (hChild : ∀ᵐ t ∂(μ.prod γ), ∀ i, Measure.map (Cstar i t) (ν i)=ρ i) :
    Measure.map (fun t : (H×A)×(∀ i, S i) =>
      ((t.1.1,Gstar t.1.1 t.1.2),fun i => Cstar i t.1 (t.2 i)))
      ((μ.prod γ).prod (Measure.pi ν)) =
      (μ.prod ρg).prod (Measure.pi ρ) := by
  let F := fun t : (H×A)×(∀ i,S i) => (t.1,fun i => Cstar i t.1 (t.2 i))
  let G := fun t : H×A => (t.1,Gstar t.1 t.2)
  have hF : Measurable F := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro i
    exact (hc i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hG : Measurable G := measurable_fst.prodMk hg
  change Measure.map ((Prod.map G id) ∘ F) ((μ.prod γ).prod (Measure.pi ν)) = _
  rw [← Measure.map_map (hG.prodMap measurable_id) hF,
    adaptive_child_map (μ.prod γ) ν ρ Cstar hc hChild,
    ← Measure.map_prod_map _ _ hG measurable_id,adaptive_pair_map μ γ ρg Gstar hg hGain,
    Measure.map_id]

end
end ColdStartV13.VisitAdaptiveIndependence
