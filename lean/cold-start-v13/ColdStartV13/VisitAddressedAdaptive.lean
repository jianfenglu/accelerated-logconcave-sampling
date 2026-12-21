import ColdStartV13.VisitSubtreeTape
import ColdStartV13.VisitAdaptiveIndependence

/-! Adaptive scalar-cylinder composition. The source addressed scalar
law is disintegrated before reinterpreting each child at its selected
entry state, so no transformed child independence is assumed. -/
namespace ColdStartV13.VisitAddressedAdaptive

open ColdStartV13.VisitAdaptiveIndependence ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSubtreeTape
open MeasureTheory ProbabilityTheory

noncomputable section

/-- A one-child fixed-state law on the original infinite realization
can be pulled through an injective finite scalar cylinder. -/
theorem raw_law_of_full {d : ℕ} {I E : Type*} [Fintype I] [MeasurableSpace E]
    (addr : I → Address d) (hi : Function.Injective addr) (ν : Measure E)
    (f : (I → ℝ) → E) (hf : Measurable f)
    (h : HasLaw (fun ω : Realization d => f (fun i => ω (addr i))) ν (baseMeasure d)) :
    (Measure.pi (fun _ : I => gaussianReal 0 1)).map f = ν := by
  have hCylinder := indexed_cylinder_gaussian addr hi
  calc
    _ = ((baseMeasure d).map (fun (ω : Realization d) i => ω (addr i))).map f :=
      congrArg (Measure.map f) hCylinder.map_eq.symm
    _ = (baseMeasure d).map (f ∘ fun (ω : Realization d) i => ω (addr i)) :=
      AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hCylinder.aemeasurable
    _ = _ := h.map_eq

/-- After conditioning on any measured function of disjoint past
addresses, each child may use that entire state as its parameter. The
siblings are truly jointly Gaussian when each fixed-state source
map has its stated standard law. -/
theorem scalar_address_array_joint {d : ℕ} {I J H E : Type*} {S : J → Type*}
    [Fintype I] [Fintype J] [∀ j, Fintype (S j)] [MeasurableSpace H] [MeasurableSpace E]
    (past : I → Address d) (addr : ∀ j, S j → Address d)
    (hAddr : Function.Injective (Sigma.uncurry addr))
    (hFresh : ∀ i j, past i ≠ Sigma.uncurry addr j)
    (state : (I → ℝ) → H) (hState : Measurable state)
    (ν : J → Measure E) [∀ j, IsProbabilityMeasure (ν j)]
    (F : (j : J) → H → (S j → ℝ) → E)
    (hF : ∀ j, Measurable (Function.uncurry (F j)))
    (hFull : ∀ j h, HasLaw (fun ω : Realization d => F j h (fun v => ω (addr j v)))
      (ν j) (baseMeasure d)) :
    let enter := fun ω : Realization d => state (fun i => ω (past i))
    (baseMeasure d).map (fun ω => (enter ω, fun j => F j (enter ω) (fun v => ω (addr j v)))) =
      ((baseMeasure d).map enter).prod (Measure.pi ν) := by
  intro enter
  let raw := fun (ω : Realization d) j v => ω (addr j v)
  let μ := (baseMeasure d).map enter
  let γ := fun j => Measure.pi (fun _ : S j => gaussianReal 0 1)
  have hEnter : Measurable enter :=
    hState.comp (Measurable.of_eval (fun i => measurable_pi_apply (past i)))
  have hRaw : Measurable raw :=
    Measurable.of_eval (fun j => Measurable.of_eval (fun i => measurable_pi_apply (addr j i)))
  have hCombined : (baseMeasure d).map (fun ω => (enter ω,raw ω)) = μ.prod (Measure.pi γ) :=
    grouped_gaussian_with_history past addr hAddr hFresh state hState
  have hInj (j : J) : Function.Injective (addr j) := by
    intro a b e
    have h : (⟨j,a⟩ : Σ j,S j) = ⟨j,b⟩ := hAddr e
    exact eq_of_heq ((Sigma.mk.inj_iff).mp h).2
  have hLaw (h : H) (j : J) : (γ j).map (F j h) = ν j :=
    raw_law_of_full (addr j) (hInj j) (ν j) (F j h)
      ((hF j).comp measurable_prodMk_left) (hFull j h)
  let G := fun x : H×((j : J) → S j → ℝ) => (x.1,fun j => F j x.1 (x.2 j))
  have hG : Measurable G := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro j
    exact (hF j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  change (baseMeasure d).map (G ∘ fun ω => (enter ω,raw ω)) = μ.prod (Measure.pi ν)
  rw [← Measure.map_map hG (hEnter.prodMk hRaw),hCombined]
  exact adaptive_child_map μ γ ν F hF (Filter.Eventually.of_forall hLaw)

end
end ColdStartV13.VisitAddressedAdaptive
