import ColdStartV13.WeightedBochnerNoncompact

open MeasureTheory Set Filter InnerProductSpace Finset
open scoped ENNReal Topology
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.WeightedRowBochner ColdStartV13.WeightedBochnerNoncompact
open private partial_contDiff from ColdStartV13.GaussianSobolev

namespace ColdStartV13.WeightedBochnerOperator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
/-- Bochner with the Hessian controlled as an operator, without replacing
it by a sum of norms of entries (which would lose a dimension factor). -/
theorem weighted_row_curvature_bochner (W : V ι→ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun z => Real.exp (-W z)) (volume : Measure (V ι)))
    (U : ι→V ι→ℝ) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hScore : ∀ i, MemLp (partialD i W) 2 (gibbs W))
    {B L : ℝ} (hB : 0≤B) (_hL : 0≤L) (h0 : ∀ i z, ‖U i z‖ ≤ B)
    (h1 : ∀ i j z, ‖partialD j (U i) z‖ ≤ B)
    (h2 : ∀ i j z, ‖partialD i (partialD j W) z‖ ≤ B)
    (hOp : ∀ z, (∑ i, ∑ j, U i z*(partialD i (partialD j W) z * U j z)) ≤
      L*(∑ i, (U i z)^2)) :
    (∫ z, (divergence W U z)^2 ∂gibbs W) ≤
      ∫ z, (L*(∑ i, (U i z)^2) + ∑ i, ∑ j, (partialD j (U i) z)^2) ∂gibbs W := by
  let p := gibbs W
  let _ : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  let S := fun i j z => U i z*(partialD i (partialD j W) z * U j z)
  let E := fun i j z => (partialD j (U i) z)^2
  have hS (i j : ι) : Integrable (S i j) p := by
    have hq : Continuous (partialD i (partialD j W)) :=
      (partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous
    have hc : Continuous (S i j) := (hU i).continuous.mul (hq.mul (hU j).continuous)
    apply Integrable.of_bound hc.aestronglyMeasurable (B*(B*B))
    exact ae_of_all _ fun z => by
      unfold S
      rw [norm_mul,norm_mul]
      exact mul_le_mul (h0 i z)
        (mul_le_mul (h2 i j z) (h0 j z) (norm_nonneg _) hB) (by positivity) hB
  have hE (i j : ι) : Integrable (E i j) p := by
    have he : Continuous (E i j) := ((partial_contDiff (k:=1) (hU i) j).continuous).pow 2
    apply Integrable.of_bound he.aestronglyMeasurable (B^2)
    exact ae_of_all _ fun z => by
      change ‖(partialD j (U i) z)^2‖ ≤ B^2
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h1 i j z) _
  have hRow (i : ι) : Integrable (fun z => (U i z)^2) p := by
    apply Integrable.of_bound ((hU i).continuous.pow 2).aestronglyMeasurable (B^2)
    exact ae_of_all _ fun z => by
      change ‖(U i z)^2‖ ≤ B^2
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h0 i z) _
  have hSum (Q : ι→ι→V ι→ℝ) (hQ : ∀ i j, Integrable (Q i j) p) :
      (∑ i, ∑ j, ∫ z, Q i j z ∂p) = ∫ z, ∑ i, ∑ j, Q i j z ∂p := by
    rw [integral_finsetSum univ (fun i _ => integrable_finsetSum _ fun j _ => hQ i j)]
    exact sum_congr rfl fun i _ => (integral_finsetSum univ (fun j _ => hQ i j)).symm
  have hIS : Integrable (fun z => ∑ i, ∑ j, S i j z) p :=
    integrable_finsetSum univ (fun i _ => integrable_finsetSum univ fun j _ => hS i j)
  have hIE : Integrable (fun z => ∑ i, ∑ j, E i j z) p :=
    integrable_finsetSum univ (fun i _ => integrable_finsetSum univ fun j _ => hE i j)
  have hIB : Integrable (fun z => L*(∑ i, (U i z)^2)) p :=
    (integrable_finsetSum univ (fun i _ => hRow i)).const_mul L
  have h := weighted_row_bochner_noncompact W hW hZ U hU hScore hB h0 h1 h2
  change (∫ z, (divergence W U z)^2 ∂p) ≤
    (∑ i, ∑ j, ∫ z, S i j z ∂p)+(∑ i, ∑ j, ∫ z, E i j z ∂p) at h
  rw [hSum S hS,hSum E hE,← integral_add hIS hIE] at h
  refine h.trans (integral_mono (hIS.add hIE) (hIB.add hIE) fun z => ?_)
  exact add_le_add (hOp z) le_rfl

end
end ColdStartV13.WeightedBochnerOperator
