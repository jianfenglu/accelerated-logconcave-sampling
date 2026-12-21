import ColdStartV13.LocalZeroGainExpectation

/-! The original supported schedule instantiates the uniform smallness
bound in the fresh-node differentiated KL theorem. -/
namespace ColdStartV13.ScheduledZeroGainExpectation
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.Precision ColdStartV13.ComparisonTableBounds
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag
open ColdStartV13.LocalZeroGainExpectation ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.ClockDefectDerivative
open scoped ContDiff NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem scheduled_gaussian_clock_KL {A K s : ℕ} {r t : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (f : ℝ→E→E)
    (hf : ∀ {u}, 0<u → u≤1 →
      LipschitzWith (⟨a A K,(a_pos (by omega)).le⟩:NNReal) (f u))
    (hF : ∀ u : ℝ, 0<u → u≤1 → ContDiff ℝ 2 (f u))
    (hr : 0<r) (hr1 : r≤1) (x : E) (ht : t∈Ioo (0:ℝ) 1) :
    let F := scheduledFrame hA hK hdy hCut f hf
    let Q := reference E
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    let A := fun u z => fderiv ℝ (fun w => T (u,w)) z
    let V := fun u z => referenceCovector (T (u,z)) (velocity T (u,z)) -
        LinearMap.trace ℝ (E×E) ((Ring.inverse (A u z)).comp
          (fderiv ℝ (fun a => velocity T (u,a)) z)).toLinearMap
    InformationTheory.klDiv (Q.map (fun z => T (t,z))) Q ≠ ⊤ ∧
      HasDerivAt (fun u => (InformationTheory.klDiv (Q.map (fun z => T (u,z))) Q).toReal)
        (∫ z,V t z ∂Q) t := by
  intro F Q T A' V
  have hSched (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :=
    scheduled_zero_rows hA hK hdy hCut f hf hr hr1 hu
  have hLip (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :=
    correction_lipschitz F hr hr1 u (hSched u hu).1 (hSched u hu).2
  have hk := scheduled_zero_small hA hK hdy hCut f hf
  have he : F.force=f := by
    unfold F scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  exact actual_gaussian_clock_KL F hr hr1 (he.symm ▸ hF) x hLip hk ht

end
end ColdStartV13.ScheduledZeroGainExpectation
