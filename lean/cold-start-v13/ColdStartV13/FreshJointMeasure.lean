import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! Joint time/tape measurability of the genuine skew on the closed
clock chart and exact retention of the mixed history/tape law. -/
namespace ColdStartV13.FreshJointMeasure
open Set MeasureTheory
noncomputable section

set_option maxHeartbeats 65000

variable {E : Type*} [MeasurableSpace E]

section Topological
variable [NormedAddCommGroup E] [BorelSpace (E×E)]

theorem skew_joint_measurable (Ψ : ℝ→E→(E×E)→(E×E))
    (hC : ∀ x z, ContinuousOn (fun t => Ψ t x z) (Icc (0:ℝ) 1))
    (hB : ∀ t∈Icc (0:ℝ) 1, Measurable (Function.uncurry (Ψ t))) :
    Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2) := by
  let P : Icc (0:ℝ) 1 → (E×(E×E))→(E×E) := fun u q => Ψ u q.1 q.2
  have hT (q : E×(E×E)) : Continuous (fun u => P u q) := (hC q.1 q.2).domRestrict
  have hS (u : Icc (0:ℝ) 1) : Measurable (P u) := hB u u.property
  change Measurable (Function.uncurry P)
  exact measurable_uncurry_of_continuous_of_measurable hT hS

end Topological

theorem skew_keeps_actual_tape {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure E) [IsProbabilityMeasure m] (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (H : Measure Ω) {pick : Ω→E×(E×E)} (hp : MeasurePreserving pick H (m.prod Γ))
    (S : E×(E×E)→E×E) (hS : Measurable S)
    (hLaw : ∀ x, Γ.map (fun z => S (x,z))=Γ) :
    MeasurePreserving (fun ω => ((pick ω).1,S (pick ω))) H (m.prod Γ) := by
  let T : E×(E×E)→E×(E×E) := fun z => (z.1,S z)
  have hT : Measurable T := measurable_fst.prodMk hS
  refine ⟨hT.comp hp.measurable,?_⟩
  change H.map (T ∘ pick)=_
  rw [← Measure.map_map hT hp.measurable,hp.map_eq]
  ext s hs
  rw [Measure.map_apply hT hs,Measure.prod_apply (hT hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  have hB : Measurable (fun z => S (x,z)) := hS.comp measurable_prodMk_left
  have hms : MeasurableSet ((fun z : E×E => (x,z)) ⁻¹' s) := measurable_prodMk_left hs
  have h := congrArg (fun μ : Measure (E×E) => μ ((fun z : E×E => (x,z)) ⁻¹' s)) (hLaw x)
  rw [Measure.map_apply hB hms] at h
  exact h

/-- The selected tape keeps its law after the *same* skew prefix at
the chosen physical clock; no resampling or measurable selection. -/
theorem actual_clock_tape {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure E) [IsProbabilityMeasure m] (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (H : Measure Ω) {pick : Ω→E×(E×E)} (hp : MeasurePreserving pick H (m.prod Γ))
    (Ψ : ℝ→E→(E×E)→(E×E))
    (hΨ : Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2))
    (u : Icc (0:ℝ) 1) (hLaw : ∀ x, Γ.map (Ψ u x)=Γ) :
    MeasurePreserving (fun ω => ((pick ω).1,Ψ u (pick ω).1 (pick ω).2)) H (m.prod Γ) :=
  skew_keeps_actual_tape m Γ H hp (fun z => Ψ u z.1 z.2)
    (hΨ.comp measurable_prodMk_left) hLaw

end
end ColdStartV13.FreshJointMeasure

#print axioms ColdStartV13.FreshJointMeasure.skew_joint_measurable
#print axioms ColdStartV13.FreshJointMeasure.skew_keeps_actual_tape
#print axioms ColdStartV13.FreshJointMeasure.actual_clock_tape
