import ColdStartV13.LocalZeroGainRN
import ColdStartV13.VisitClockCancellation

/-! Source-specific consumers of the actual zero-gain coordinates:
the second component is the exact read of the comparison-tree impulse,
and the supported schedule gives the RN defect without extra smallness. -/
namespace ColdStartV13.LocalZeroGainSource
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitClockCancellation ColdStartV13.VisitProjectionWeights
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainCoordinates ColdStartV13.LocalZeroGainRN
open ColdStartV13.Precision
open scoped ContDiff NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

theorem endpoint_second (hp : 1≤p) (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (x W G : E) :
    (phi0 F hr hr1 1 (x,(W,G))).2 = G+(1/2:ℝ) •
      (F.force r x - ColdStartV13.ForceTree.mean (ColdStartV13.VisitController.outputWeight p)
        (fun i => actualForce F hr hr1 (x,(W,G)) (ColdStartV13.VisitGrid.outIndex i))) := by
  have h := frame_clock_endpoint hp F hr hr1 x W G
  rw [phi0_eq]
  change G+(∑ j, zeroRowG p 1 j • actualForce F hr hr1 (x,(W,G)) j) = _
  simpa only [zeroRowG, actualForce, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem scheduled_phi0_source_RN {A K s : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (f : ℝ→E→E)
    (hf : ∀ {t}, 0<t → t≤1 → LipschitzWith (⟨Precision.a A K,(a_pos (by omega)).le⟩:NNReal) (f t))
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 1 (f t))
    (hr : 0<r) (hr1 : r≤1) (x : E) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let F := scheduledFrame hA hK hdy hCut f hf
    let Q := reference E
    let B := fun z : E×E => phi0 F hr hr1 u (x,z)
    Q.map B ≪ Q ∧ (fun z => llr (Q.map B) Q (B z)) =ᵐ[Q]
      fun z => Real.log (referenceDensity z)-Real.log (referenceDensity (B z))-
        Real.log (fderiv ℝ B z).det := by
  intro F Q B
  obtain ⟨hW,hG⟩ := scheduled_zero_rows hA hK hdy hCut f hf hr hr1 hu
  have hLip := correction_lipschitz F hr hr1 u hW hG
  have hk := scheduled_zero_small hA hK hdy hCut f hf
  have hs : F.force = f := by
    unfold F scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  exact phi0_source_RN F hr hr1 u hLip hk (hs.symm ▸ hF) x

end
end ColdStartV13.LocalZeroGainSource
