import ColdStartV13.VisitIgnoreGhosts
import ColdStartV13.VisitGaussianSupply

/-! The literally scheduled Gaussian scalar addresses supply all auxiliary
comparison normalizations. The auxiliary padding used in the nested proof
is integrated out: the returned vector is a map of the original tape. -/
namespace ColdStartV13.VisitProductionComparison

open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitIgnoreGhosts
open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStorageBridge
open MeasureTheory ProbabilityTheory

noncomputable section

abbrev AugAddress (p d : ℕ) := Address d ⊕ (GhostRole p × Fin d)
abbrev AugRealization (p d : ℕ) := AugAddress p d → ℝ

def augmentMeasure (p d : ℕ) : Measure (AugRealization p d) :=
  Measure.infinitePi (fun _ => gaussianReal 0 1)

theorem forget_ghosts (p d : ℕ) :
    MeasurePreserving (fun u : AugRealization p d => u ∘ Sum.inl) (augmentMeasure p d) (baseMeasure d) := by
  refine ⟨Measurable.of_eval (fun a => measurable_pi_apply (Sum.inl a : AugAddress p d)),?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P:=fun _ : AugAddress p d => gaussianReal 0 1) Sum.inl_injective

def AugSlot {p d : ℕ} (tag : List (Edge p) × NoiseRole → VectorTag p) :
    (Σ _ : Label p, Fin d) → AugAddress p d
  | ⟨.inl key,i⟩ => .inl (.inr (⟨p,tag key⟩,i))
  | ⟨.inr key,i⟩ => .inr (key,i)

theorem augSlot_injective {p d : ℕ} {tag : List (Edge p) × NoiseRole → VectorTag p}
    (h : Function.Injective tag) : Function.Injective (AugSlot (d:=d) tag) := by
  rintro ⟨a|a,i⟩ ⟨b|b,j⟩ e
  · have e₁ := Sum.inr.inj (Sum.inl.inj e)
    have eTag : tag a = tag b := eq_of_heq
      ((Sigma.mk.inj_iff (β:=fun p => VectorTag p)).mp (congrArg Prod.fst e₁)).2
    have e₂ : i=j := congrArg Prod.snd e₁
    cases h eTag
    cases e₂
    rfl
  · cases e
  · cases e
  · have h₁ := Sum.inr.inj e
    have h₂ : a=b := congrArg Prod.fst h₁
    have h₃ : i=j := congrArg Prod.snd h₁
    cases h₂
    cases h₃
    rfl

def augmentedRead {p d : ℕ} (tag : List (Edge p) × NoiseRole → VectorTag p)
    (u : AugRealization p d) : ReplayTape p d :=
  fun key => WithLp.toLp 2 (fun i => u (AugSlot tag ⟨key,i⟩))

theorem augmentedRead_map {p d : ℕ} {tag : List (Edge p) × NoiseRole → VectorTag p}
    (h : Function.Injective tag) :
    MeasurePreserving (augmentedRead (d:=d) tag) (augmentMeasure p d)
      (Measure.infinitePi (fun _ : Label p => stdGaussian (Space d))) := by
  let c : AugRealization p d → ((Σ _ : Label p,Fin d) → ℝ) := fun u i => u (AugSlot tag i)
  let curry := MeasurableEquiv.piCurry (fun (_ : Label p) (_ : Fin d) => ℝ)
  let pck : (Label p → (Fin d→ℝ)) → ReplayTape p d := fun u i => WithLp.toLp 2 (u i)
  have ht : Measurable (WithLp.toLp 2 : (Fin d→ℝ) → Space d) := by fun_prop
  have hc : Measurable c := Measurable.of_eval (fun i => measurable_pi_apply (AugSlot tag i))
  have hp : Measurable pck := Measurable.of_eval (fun i => ht.comp (measurable_pi_apply i))
  have h₁ : (augmentMeasure p d).map c =
      Measure.infinitePi (fun _ : (Σ _ : Label p,Fin d) => gaussianReal 0 1) :=
    Measure.map_infinitePi_infinitePi_of_inj (augSlot_injective h)
  have h₂ : (Measure.infinitePi (fun _ : (Σ _ : Label p,Fin d) => gaussianReal 0 1)).map curry =
      Measure.infinitePi (fun _ : Label p => Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (_ : Label p) (_ : Fin d) => gaussianReal 0 1))
  have h₃ : (Measure.infinitePi (fun _ : Label p => Measure.pi (fun _ : Fin d => gaussianReal 0 1))).map pck =
      Measure.infinitePi (fun _ : Label p => stdGaussian (Space d)) := by
    change (Measure.infinitePi _).map (fun u (i : Label p) => WithLp.toLp 2 (u i)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => ht)]
    simp only [map_pi_eq_stdGaussian]
  refine ⟨hp.comp (curry.measurable.comp hc),?_⟩
  change (augmentMeasure p d).map (pck ∘ (curry ∘ c)) = _
  rw [← Measure.map_map hp (curry.measurable.comp hc),← Measure.map_map curry.measurable hc,h₁,h₂,h₃]

def productionRead {p d : ℕ} (tag : List (Edge p) × NoiseRole → VectorTag p)
    (u : Realization d) : ReplayTape p d
  | .inl key => WithLp.toLp 2 (readVector u (tag key))
  | .inr _ => 0

theorem productionRead_measurable {p d : ℕ} (tag : List (Edge p) × NoiseRole → VectorTag p) :
    Measurable (productionRead (d:=d) tag) := by
  apply Measurable.of_eval
  rintro (key|key)
  · have hm : Measurable (WithLp.toLp 2 : Vec d → Space d) := by fun_prop
    exact hm.comp (Measurable.of_eval (fun i => measurable_pi_apply (Sum.inr (⟨p,tag key⟩,i) : Address d)))
  · exact measurable_const

theorem physical_tag_injective (p t : ℕ) :
    Function.Injective (fun key : List (Edge p) × NoiseRole => VectorTag.physicalVisit t key.1 key.2) :=
  fun _ _ h => Prod.ext (VectorTag.physicalVisit.inj h).2.1 (VectorTag.physicalVisit.inj h).2.2

theorem decoder_tag_injective (p : ℕ) :
    Function.Injective (fun key : List (Edge p) × NoiseRole => VectorTag.decoderVisit key.1 key.2) :=
  fun _ _ h => Prod.ext (VectorTag.decoderVisit.inj h).1 (VectorTag.decoderVisit.inj h).2

variable {A K s d : ℕ}

theorem production_replay_standard (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) (cfg : Config (s*A) d)
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) (h : History (s*A) d)
    {tag : List (Edge (s*A)) × NoiseRole → VectorTag (s*A)} (ht : Function.Injective tag) :
    HasLaw (replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h ∘ productionRead tag)
      (stdGaussian (Space d)) (baseMeasure d) := by
  let R := replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h
  have hB := forget_ghosts (s*A) d
  have hA₀ := augmentedRead_map (d:=d) ht
  have hC := addressed_tape_law M hA hK hdy hcut (k+1) n cfg live hDepth
  have hr : Measurable R :=
    (compile M hA hK hdy hcut (k+1) n cfg live hDepth).runMeasurable.comp
      (measurable_prodMk_left.comp hC.measurable)
  have hm : Measurable (R ∘ productionRead tag) := hr.comp (productionRead_measurable tag)
  have he : (R ∘ productionRead tag) ∘ (fun u : AugRealization (s*A) d => u ∘ Sum.inl) =
      R ∘ augmentedRead tag := by
    funext u
    exact replay_no_ghosts M hA hK hdy hcut k n cfg live hDepth h _ _ (fun _ => rfl)
  refine ⟨hm.aemeasurable,?_⟩
  change (baseMeasure d).map (R ∘ productionRead tag) = _
  rw [← hB.map_eq, Measure.map_map hm hB.measurable,he,← Measure.map_map hr hA₀.measurable,hA₀.map_eq]
  exact addressed_replay_standard M hA hK hdy hcut (k+1) n cfg live hDepth h

end
end ColdStartV13.VisitProductionComparison
