import ColdStartV13.PhysicalLengthReplay
import ColdStartV13.FixedHistoryKernel

/-! # The actual random-length v13 comparison: regular conditional law

The retained history contains scalar lengths at the first j steps,
not their generating Gaussian pairs or any future innovations.
The Markov kernel is the explicit pushforward of the independent
Gaussian phase tape with those lengths substituted. -/
namespace ColdStartV13.RandomLengthDisintegration
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.PhysicalLengthReplay ColdStartV13.FixedHistoryKernel
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitOuterArithmetic

noncomputable section

def lengthPairLaw : Measure (ℝ×ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance lengthPairLaw_probability : IsProbabilityMeasure lengthPairLaw := by
  unfold lengthPairLaw; infer_instance

def lengthPairTape : Measure (ℕ→ℝ×ℝ) := Measure.infinitePi fun _ => lengthPairLaw

instance lengthPairTape_probability : IsProbabilityMeasure lengthPairTape := by
  unfold lengthPairTape; infer_instance

def pastLengths (j : ℕ) (h : ℕ→ℝ×ℝ) (i : Fin j) : ℝ := observedLengths h i.val

theorem pastLengths_measurable (j : ℕ) : Measurable (pastLengths j) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by
    unfold sampleLength
    fun_prop
  exact h.comp (measurable_pi_apply (i:ℕ))

def pastLaw (j : ℕ) : Measure (Fin j → ℝ) := lengthPairTape.map (pastLengths j)

instance pastLaw_probability (j : ℕ) : IsProbabilityMeasure (pastLaw j) :=
  (Measure.isProbabilityMeasure_map_iff (pastLengths_measurable j).aemeasurable).2 inferInstance

theorem pastLaw_pi (j : ℕ) :
    pastLaw j =
      Measure.pi (fun _ : Fin j => lengthPairLaw.map
        (fun z => sampleLength (1/16) z.1 z.2)) := by
  let ell := fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2
  have hm : Measurable ell := by unfold ell sampleLength; fun_prop
  let r : (ℕ→ℝ×ℝ) → (Fin j→ℝ×ℝ) := fun z i => z i.val
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hE : pastLengths j = (fun z : Fin j→ℝ×ℝ => fun i => ell (z i)) ∘ r := rfl
  unfold pastLaw lengthPairTape
  have hm2 : Measurable (fun z : Fin j→ℝ×ℝ => fun i : Fin j => ell (z i)) :=
    Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i))
  rw [hE,← Measure.map_map hm2 hr,
    show r = (fun z : ℕ→ℝ×ℝ => fun i : Fin j => z i.val) from rfl,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_map_pi _ (fun _ => hm),Measure.infinitePi_eq_pi]

open Classical in
def completePast (j : ℕ) (h : Fin j → ℝ) (i : ℕ) : ℝ :=
  if hi : i<j then h ⟨i,hi⟩ else (1/32:ℝ)

theorem completePast_measurable (j : ℕ) : Measurable (completePast j) := by
  apply Measurable.of_eval
  intro i
  unfold completePast
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem completePast_check (j i : ℕ) (h : ℕ→ℝ×ℝ) (hi : i<j) :
    completePast j (pastLengths j h) i = observedLengths h i := by
  rw [completePast,dite_eq_left hi]
  rfl

variable {p d : ℕ} {q L : ℝ}

def frozenPastReplay (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : (Fin j→ℝ) × (Phase d×(ℕ→Innovation p n d))) : Phase d :=
  phaseReplay F n ξ j (completePast j z.1,z.2)

theorem frozenPastReplay_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (frozenPastReplay F n ξ j) :=
  (phaseReplay_measurable F n ξ j).comp
    (((completePast_measurable j).comp measurable_fst).prodMk measurable_snd)

def pastKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (Fin j → ℝ) (Phase d) :=
  frozenKernel (noiseTape p n d) (frozenPastReplay F n ξ j) (frozenPastReplay_measurable F n ξ j)

instance pastKernel_markov (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (pastKernel F n ξ j) := by
  unfold pastKernel
  infer_instance

theorem pastKernel_eq_frozenPhase (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (h : ℕ→ℝ×ℝ) :
    pastKernel F n ξ j (pastLengths j h) = phaseLaw F n ξ h j := by
  unfold pastKernel
  rw [frozenKernel_apply,← phaseReplayLaw_eq_frozen F n ξ h j]
  congr 1
  funext z
  exact phaseReplay_congr_history F n ξ j z (fun i hi => completePast_check j i h hi)

def actualJoint (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measure ((Fin j→ℝ)×Phase d) :=
  (lengthPairTape.prod (noiseTape p n d)).map (fun z =>
    (pastLengths j z.1,phaseReplay F n ξ j (observedLengths z.1,z.2)))

theorem actualJoint_eq_compProd (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    actualJoint F n ξ j = pastLaw j ⊗ₘ pastKernel F n ξ j := by
  unfold pastLaw pastKernel
  rw [← observed_history_eq_compProd lengthPairTape (noiseTape p n d) (pastLengths_measurable j)
    (frozenPastReplay F n ξ j) (frozenPastReplay_measurable F n ξ j)]
  unfold actualJoint
  congr 1
  funext z
  exact Prod.ext rfl (phaseReplay_congr_history F n ξ j z.2
    (fun i hi => (completePast_check j i z.1 hi).symm))

theorem actualJoint_fst (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    (actualJoint F n ξ j).fst = pastLaw j := by
  rw [actualJoint_eq_compProd,Measure.fst_compProd]

instance actualJoint_finite (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsFiniteMeasure (actualJoint F n ξ j) := by
  rw [actualJoint_eq_compProd]
  infer_instance

theorem pastKernel_eq_condKernel_ae (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    ∀ᵐ h ∂pastLaw j, pastKernel F n ξ j h = (actualJoint F n ξ j).condKernel h := by
  have hj : actualJoint F n ξ j = (actualJoint F n ξ j).fst ⊗ₘ pastKernel F n ξ j := by
    rw [actualJoint_fst,actualJoint_eq_compProd]
  simpa only [actualJoint_fst] using eq_condKernel_of_measure_eq_compProd _ hj

end
end ColdStartV13.RandomLengthDisintegration
