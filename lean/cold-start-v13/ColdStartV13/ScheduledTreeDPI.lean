import ColdStartV13.PhysicalFullTreeProjection
import ColdStartV13.ScheduledComparisonLaw

/-! The actual pre-noise comparison KL is the readout of a full-tree
rendering. Its exact pointwise rendering identity is separate from the
absolute-continuity and log-defect estimates on the block transform. -/
namespace ColdStartV13.ScheduledTreeDPI
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap Filter
open ColdStartV13.PhysicalFullTreeProjection ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonMomentStep ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}

def renderedFullTree {p H d : ℕ} (A' : Input p H d → ArraySpace (actualCount p H) d)
    (z : Input p H d) : Space d×ArraySpace (actualCount p H) d :=
  (z.1.1+(1/2:ℝ) • readBlock (rootSlot p H) (A' z),A' z)

theorem renderedFullTree_measurable {p H d : ℕ} {A' : Input p H d → ArraySpace (actualCount p H) d}
    (hA' : Measurable A') : Measurable (renderedFullTree A') := by
  unfold renderedFullTree
  fun_prop

set_option maxHeartbeats 700000 in
theorem actual_preNoise_le_rendered_tree (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (history : ℕ→ℝ×ℝ) (j : ℕ) (π : Measure (Space d)) [IsProbabilityMeasure π]
    (hp : 1 ≤ p)
    {A' : Input p (n+1) d → ArraySpace (actualCount p (n+1)) d} (hA' : Measurable A')
    (hRead :
      (fun z => (lift (actualDirection p (n+1) (history j).1 (history j).2)).adjoint (A' z))
         =ᵐ[(phaseLaw F n ξ history j).prod (baseLaw p (n+1) d)]
        frozenImpulse F n (history j).1 (history j).2) :
    let P := (phaseLaw F n ξ history j).prod (baseLaw p (n+1) d)
    let b := length (history j).1 (history j).2
    klDiv (beforeNoiseLaw (phaseLaw F n ξ history j) (baseLaw p (n+1) d) b
        (frozenImpulse F n (history j).1 (history j).2))
      ((heatLaw π (1-b^2)).prod (stdGaussian (Space d))) ≤
    klDiv (P.map (renderedFullTree A'))
      ((heatLaw π (3/4)).prod (stdGaussian (ArraySpace (actualCount p (n+1)) d))) := by
  intro P b
  let : IsProbabilityMeasure (phaseLaw F n ξ history j) := (phaseLaw_hasMoment F n ξ history j).1
  let : IsProbabilityMeasure P := inferInstance
  let g := renderedFullTree A'
  let β := P.map g
  have hg : Measurable g := renderedFullTree_measurable hA'
  let : IsProbabilityMeasure β := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  let out := fullTreeRead p (n+1) d (history j).1 (history j).2
  have hout : Measurable out := FullTreeEntropyProjection.treeRead_measurable _ _ _ _
  have hPhysical : β.map out = beforeNoiseLaw (phaseLaw F n ξ history j) (baseLaw p (n+1) d) b
      (frozenImpulse F n (history j).1 (history j).2) := by
    unfold β beforeNoiseLaw
    rw [Measure.map_map hout hg]
    apply Measure.map_congr
    filter_upwards [hRead] with z hz
    change out (renderedFullTree A' z) = _
    unfold out renderedFullTree
    rw [fullTreeRead_from_position,hz]
    rfl
  rw [← hPhysical]
  exact physical_pair_entropy_le_tree π hp (history j).1 (history j).2 β

end
end ColdStartV13.ScheduledTreeDPI

