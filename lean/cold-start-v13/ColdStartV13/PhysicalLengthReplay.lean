import ColdStartV13.ComparisonLengthContinuous
import ColdStartV13.InfiniteTapeReplay

/-! Replay the actual frozen scalar lengths on the genuine infinite
Gaussian tape, and identify each output with the already verified
finite physical phase law. -/
namespace ColdStartV13.PhysicalLengthReplay

open MeasureTheory ProbabilityTheory
open ColdStartV13.InfiniteTapeReplay ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonMomentStep ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitOuterArithmetic

noncomputable section

abbrev Phase (d : ℕ) := Space d × Space d

abbrev Innovation (p n d : ℕ) := NoiseBlock p (n+1) d × Phase d

def seedLaw (d : ℕ) : Measure (Phase d) :=
  (stdGaussian (Space d)).prod (stdGaussian (Space d))

instance seedLaw_probability (d : ℕ) : IsProbabilityMeasure (seedLaw d) := by
  unfold seedLaw; infer_instance

def innovationLaw (p n d : ℕ) : Measure (Innovation p n d) :=
  (baseLaw p (n+1) d).prod (seedLaw d)

instance innovationLaw_probability (p n d : ℕ) : IsProbabilityMeasure (innovationLaw p n d) := by
  unfold innovationLaw; infer_instance

def noiseTape (p n d : ℕ) : Measure (Phase d × (ℕ→Innovation p n d)) :=
  (seedLaw d).prod (Measure.infinitePi fun _ => innovationLaw p n d)

instance noiseTape_probability (p n d : ℕ) : IsProbabilityMeasure (noiseTape p n d) := by
  unfold noiseTape; infer_instance

variable {p d : ℕ} {q L : ℝ}

def physicalAtLength (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (z : ℝ×(Phase d×Innovation p n d)) : Phase d :=
  let b := z.1/2
  let pre := beforeNoise b (impulseAtLength F n z.1) (z.2.1,z.2.2.1)
  physicalNoises b ξ (pre,z.2.2.2)

theorem physicalAtLength_continuous (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) :
    Continuous (physicalAtLength F n ξ) := by
  let D := ℝ×(Phase d×Innovation p n d)
  let c : D → ℝ := fun z => z.1/2
  let phase : D → Phase d := fun z => z.2.1
  let base : D → NoiseBlock p (n+1) d := fun z => z.2.2.1
  let noise : D → Phase d := fun z => z.2.2.2
  have hb : Continuous c := continuous_fst.div_const 2
  have hP : Continuous phase := continuous_fst.comp continuous_snd
  have hB : Continuous base := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hN : Continuous noise := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hW : Continuous (fun z : D => impulseAtLength F n z.1 (phase z,base z)) :=
    (impulseAtLength_continuous F n).comp (continuous_fst.prodMk (hP.prodMk hB))
  have hX := (continuous_fst.comp hP).add (hb.smul hW)
  let S : Space d →L[ℝ] Space d := Real.sqrt ξ • ContinuousLinearMap.id ℝ _
  let S' : Space d →L[ℝ] Space d := (Real.sqrt (1+ξ))⁻¹ • ContinuousLinearMap.id ℝ _
  have hGN : Continuous (fun z : D => Real.sqrt ξ • (noise z).2) :=
    S.continuous.comp (continuous_snd.comp hN)
  have hR : Continuous (fun z : D => (Real.sqrt (1+ξ))⁻¹ •
      (impulseAtLength F n z.1 (phase z,base z)+Real.sqrt ξ • (noise z).2)) :=
    S'.continuous.comp (hW.add hGN)
  exact (hX.add (hb.smul (continuous_fst.comp hN))).prodMk hR

theorem one_step_pushforward (F : Frame p q L (Space d)) (n : ℕ) (ξ s : ℝ)
    (μ : Measure (Phase d)) [IsProbabilityMeasure μ] :
    (μ.prod (innovationLaw p n d)).map (fun z => physicalAtLength F n ξ (s,z)) =
      noisyPhase (beforeNoiseLaw μ (baseLaw p (n+1) d) (s/2) (impulseAtLength F n s)) (s/2) ξ := by
  let β := baseLaw p (n+1) d
  let γ := seedLaw d
  let b := s/2
  let f := beforeNoise b (impulseAtLength F n s)
  let g := physicalNoises (E:=Space d) b ξ
  have hf : Measurable f := by
    have hm : Measurable (fun z : Input p (n+1) d => impulseAtLength F n s z) :=
      (impulseAtLength_continuous F n).measurable.comp (measurable_const.prodMk measurable_id)
    exact ((measurable_fst.comp measurable_fst).add (hm.const_smul b)).prodMk hm
  obtain ⟨_,hL⟩ := physicalNoises_lipschitz (E:=Space d) b ξ
  have hg : Measurable g := hL.continuous.measurable
  let A := (MeasurableEquiv.prodAssoc : (Phase d×NoiseBlock p (n+1) d)×Phase d ≃ᵐ
    Phase d×Innovation p n d)
  have ha : (((μ.prod β).prod γ).map A) = μ.prod (β.prod γ) := Measure.prodAssoc_prod
  have hm := Measure.map_prod_map (μ.prod β) γ hf (measurable_id (α:=Phase d))
  rw [Measure.map_id] at hm
  change (μ.prod (β.prod γ)).map (fun z => physicalAtLength F n ξ (s,z)) =
    (((μ.prod β).map f).prod γ).map g
  have hcomp : Prod.map f id = (Prod.map f id ∘ A.symm) ∘ A := by funext z; simp
  rw [hm,hcomp,← Measure.map_map ((hf.prodMap measurable_id).comp A.symm.measurable) A.measurable,
    ha,Measure.map_map hg ((hf.prodMap measurable_id).comp A.symm.measurable)]
  rfl

def transition (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (i : ℕ) (z : (ℕ→ℝ)×(Phase d×Innovation p n d)) : Phase d :=
  physicalAtLength F n ξ (z.1 i,z.2)

theorem transition_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (i : ℕ) :
    Measurable (transition F n ξ i) :=
  (physicalAtLength_continuous F n ξ).measurable.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

def phaseReplay (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (z : (ℕ→ℝ)×(Phase d×(ℕ→Innovation p n d))) : Phase d :=
  replay (transition F n ξ) j z

theorem phaseReplay_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (phaseReplay F n ξ j) :=
  replay_measurable _ (transition_measurable F n ξ) j

theorem phaseReplay_congr_history (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (x : Phase d×(ℕ→Innovation p n d)) {h h' : ℕ→ℝ}
    (hc : ∀ i<j, h i = h' i) :
    phaseReplay F n ξ j (h,x) = phaseReplay F n ξ j (h',x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [phaseReplay,replay,transition]
    rw [hc j (by omega)]
    exact congrArg (fun u => physicalAtLength F n ξ (h' j,u,x.2 j)) (ih (fun i hi => hc i (by omega)))

def observedLengths (history : ℕ→ℝ×ℝ) : ℕ→ℝ :=
  fun j => sampleLength (1/16) (history j).1 (history j).2

theorem phaseReplayLaw_eq_frozen (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (j : ℕ) :
    (noiseTape p n d).map (fun z => phaseReplay F n ξ j (observedLengths history,z)) =
      phaseLaw F n ξ history j := by
  change replayLaw (fun _ => innovationLaw p n d) (seedLaw d) (transition F n ξ)
    (observedLengths history) j = phaseLaw F n ξ history j
  induction j with
  | zero => rw [replayLaw_zero]; rfl
  | succ j ih =>
    rw [replayLaw_succ _ _ _ (transition_measurable F n ξ) _ _ 0,ih]
    let : IsProbabilityMeasure (phaseLaw F n ξ history j) :=
      (phaseLaw_hasMoment F n ξ history j).1
    change ((phaseLaw F n ξ history j).prod (innovationLaw p n d)).map
      (fun z => physicalAtLength F n ξ (observedLengths history j,z)) = _
    rw [one_step_pushforward]
    have hI : impulseAtLength F n (observedLengths history j) =
        frozenImpulse F n (history j).1 (history j).2 :=
      funext (impulseAtLength_actual F n (history j).1 (history j).2)
    have hB : observedLengths history j/2 = length (history j).1 (history j).2 := by
      unfold observedLengths length; ring
    rw [hI,hB]
    rfl

end
end ColdStartV13.PhysicalLengthReplay
