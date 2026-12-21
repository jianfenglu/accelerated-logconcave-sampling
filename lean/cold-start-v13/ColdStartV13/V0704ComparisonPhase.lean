import ColdStartV13.V0704PhaseArithmetic
import ColdStartV13.VisitIdealDriverStep

/-! The genuine frozen comparison step at a manuscript length. This small
module only uses the original Gaussian pair/innovation definitions; no
off-tree pricing assumptions or local-law comparison are imported. -/
namespace ColdStartV13.V0704ComparisonPhase
open MeasureTheory ProbabilityTheory VisitArrayConditioning VisitOuterArithmetic
open PhysicalLengthReplay ComparisonLengthContinuous ComparisonPhysicalDraws
open ComparisonMomentStep ComparisonTableTree ScheduledComparisonLaw VisitIdealDriverStep
open V0704PhaseArithmetic (phaseRead observe observe_measurable observe_eq)
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "E" => Space d

/-- Reassociate the two final independent normals without reordering any
of the coordinates used by the scheduled comparison force. -/
theorem scheduled_read (F : Frame p q L E) (n : ℕ) (ξ : ℝ) (w : E×E) (u v : ℝ) :
    let s := sampleLength (1/16) u v
    phaseRead w.1 (s/2) ξ ((baseLaw p (n+1) d).map (fun z=>frozenImpulse F n u v (w,z))) =
      (innovationLaw p n d).map (fun z=>physicalAtLength F n ξ (s,w,z)) := by
  intro s
  let γ := stdGaussian E
  let Q := baseLaw p (n+1) d
  let Y := NoiseBlock p (n+1) d
  let f := fun z : Y=>frozenImpulse F n u v (w,z)
  obtain ⟨_,hL⟩ := frozenImpulse_lipschitz F n u v
  have hm : Measurable f := hL.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  change (((Q.map f).prod γ).prod γ).map (observe w.1 (s/2) ξ)=(Q.prod (γ.prod γ)).map _
  rw [V0704LengthMixture.regrouped Q γ hm (observe_measurable w.1 (s/2) ξ)]
  congr 1
  funext z
  rw [observe_eq]
  simp only [s,f,physicalAtLength,beforeNoise,impulseAtLength_actual]

/-- The comparison expressed directly by the scalar Markov kernel at the
length generated from the two real seeds. -/
theorem fixedStepAtSeeds (F : Frame p q L E) (n : ℕ) (ξ : ℝ) (w : E×E) (u v : ℝ) :
    let s := sampleLength (1/16) u v
    phaseRead w.1 (s/2) ξ ((baseLaw p (n+1) d).map (fun z=>frozenImpulse F n u v (w,z))) =
      fixedStep F n ξ s w := by
  intro s
  have hR : Measurable (fun z : (E×E)×Innovation p n d=>physicalAtLength F n ξ (s,z)) :=
    (physicalAtLength_continuous F n ξ).measurable.comp (measurable_const.prodMk measurable_id)
  rw [fixedStep,Kernel.map_apply _ hR,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hR measurable_prodMk_left]
  exact scheduled_read F n ξ w u v

end
end ColdStartV13.V0704ComparisonPhase
#print axioms ColdStartV13.V0704ComparisonPhase.fixedStepAtSeeds
