import Mathlib.Probability.Independence.InfinitePi

/-! Finite independent-label codecs for nested comparison Gaussian tapes. -/
namespace ColdStartV13.NamedGaussianCodec
open MeasureTheory ProbabilityTheory

noncomputable section

variable {E : Type} [MeasurableSpace E] (γ : Measure E) [IsProbabilityMeasure γ]

abbrev product {I : Type} [Fintype I] : Measure (I → E) := Measure.pi (fun _ : I => γ)

theorem eval_preserves :
    MeasurePreserving (fun ω : Unit → E => ω ()) (product γ) γ :=
  measurePreserving_eval (fun _ : Unit => γ) ()

theorem sum_split {I J : Type} [Fintype I] [Fintype J] :
    MeasurePreserving (fun ω : I ⊕ J → E => (ω ∘ Sum.inl,ω ∘ Sum.inr))
      (product γ) ((product γ : Measure (I → E)).prod (product γ : Measure (J → E))) :=
  measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J => γ)

theorem sigma_split {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] :
    MeasurePreserving (fun ω : (Σ i,J i) → E => fun i j => ω ⟨i,j⟩)
      (product γ) (Measure.pi (fun _ : I => product γ : (i : I) → Measure (J i → E))) := by
  refine ⟨(MeasurableEquiv.piCurry (fun (_ : I) _ => E)).measurable,?_⟩
  change (Measure.pi (fun _ : Σ i,J i => γ)).map
    (MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => E)) =
       Measure.pi (fun i : I => Measure.pi (fun _ : J i => γ))
  simp_rw [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_map_piCurry (fun (i : I) (_ : J i) => γ)

theorem labelled_iid {I Λ : Type} [Fintype I] (addr : I → Λ) (hi : Function.Injective addr) :
    MeasurePreserving (fun ω : Λ → E => ω ∘ addr) (Measure.infinitePi (fun _ : Λ => γ))
      (product γ) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (addr i)),?_⟩
  change (Measure.infinitePi (fun _ : Λ => γ)).map
    (fun (ω : Λ → E) (i : I) => ω (addr i)) = Measure.pi (fun _ : I => γ)
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : Λ => γ) hi

theorem node_product {I J : Type} [Fintype I] [Fintype J]
    {R : I → Type} [∀ i, Fintype (R i)] {O : J → Type} [∀ j, Fintype (O j)]
    {T : I → Type} [∀ i, MeasurableSpace (T i)] {U : J → Type} [∀ j, MeasurableSpace (U j)]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)]
    (η : ∀ j, Measure (U j)) [∀ j, IsProbabilityMeasure (η j)]
    (f : ∀ i, (R i → E) → T i) (g : ∀ j, (O j → E) → U j)
    (hf : ∀ i, MeasurePreserving (f i) (product γ) (ν i))
    (hg : ∀ j, MeasurePreserving (g j) (product γ) (η j)) :
    MeasurePreserving (fun ω : (((Unit ⊕ (Σ i,R i)) ⊕ Unit) ⊕ (Σ j,O j)) → E =>
      (((ω (.inl (.inl (.inl ()))),fun i => f i (fun x => ω (.inl (.inl (.inr ⟨i,x⟩))))),
        ω (.inl (.inr ()))),fun j => g j (fun x => ω (.inr ⟨j,x⟩))))
      (product γ) (((γ.prod (Measure.pi ν)).prod γ).prod (Measure.pi η)) := by
  have hr := (measurePreserving_pi (fun _ => product γ) ν hf).comp (sigma_split γ)
  have ho := (measurePreserving_pi (fun _ => product γ) η hg).comp (sigma_split γ)
  have hfirst := ((eval_preserves γ).prod hr).comp (sum_split γ)
  have hs := (hfirst.prod (eval_preserves γ)).comp (sum_split γ)
  exact (hs.prod ho).comp (sum_split γ)

end
end ColdStartV13.NamedGaussianCodec
