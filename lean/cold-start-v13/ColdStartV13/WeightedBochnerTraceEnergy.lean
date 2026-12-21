import ColdStartV13.WeightedRowBochner
import ColdStartV13.WeightedSobolevCutoff

open MeasureTheory Set Filter InnerProductSpace Finset
open scoped ENNReal Topology
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.WeightedRowBochner
open private partial_contDiff partial_mul from ColdStartV13.GaussianSobolev
open private χ χ_smooth χ_support χ_mem χ_bound χ_approx from ColdStartV13.WeightedSobolevCutoff

namespace ColdStartV13.WeightedBochnerTraceEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1300000 in
/-- Exact signed trace identity by a smooth spatial cutoff. Only the
natural weighted row and first-work integrability is required, with no
global coordinate bound on rows, derivatives, or the Hessian. -/
theorem weighted_row_bochner_trace_energy (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : ι → V ι → ℝ) (hU : ∀ i, ContDiff ℝ 2 (U i))
    (hL2 : ∀ i, MemLp (U i) 2 (gibbs W))
    (hD2 : ∀ i j, MemLp (partialD j (U i)) 2 (gibbs W))
    (hWork : ∀ i, MemLp (fun z => partialD i W z * U i z) 2 (gibbs W))
    (hHess : ∀ i j, Integrable
      (fun z => U i z * (partialD i (partialD j W) z * U j z)) (gibbs W)) :
    (∫ z, (divergence W U z)^2 ∂gibbs W) =
      (∑ i, ∑ j, ∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂gibbs W) +
      ∑ i, ∑ j, ∫ z, partialD j (U i) z * partialD i (U j) z ∂gibbs W := by
  let p := gibbs W
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  let C : ℕ → V ι → ℝ := χ
  let T : ℕ → ι → V ι → ℝ := fun n i z => C n z * U i z
  obtain ⟨K,hK,hKb⟩ := χ_bound (E:=V ι)
  have hT (n : ℕ) (i : ι) : ContDiff ℝ 2 (T n i) :=
    ((χ_smooth n).of_le (by simp)).mul (hU i)
  have hTc (n : ℕ) (i : ι) : HasCompactSupport (T n i) := (χ_support n).mul_right
  have hC0 (n : ℕ) (z : V ι) : ‖C n z‖ ≤ 1 := by
    have h := χ_mem n z
    change 0 ≤ C n z ∧ C n z ≤ 1 at h
    simpa only [Real.norm_of_nonneg h.1] using h.2
  have hCD (n : ℕ) (i : ι) (z : V ι) : ‖partialD i (C n) z‖ ≤ K := by
    unfold partialD
    have hb : ‖basisDir i‖ = 1 := by simp [basisDir]
    exact ((fderiv ℝ (C n) z).le_opNorm _).trans (by rw [hb,mul_one]; exact hKb n z)
  have hProd (n : ℕ) (i j : ι) (z : V ι) :
      partialD j (T n i) z = partialD j (C n) z * U i z + C n z * partialD j (U i) z := by
    exact partial_mul ((χ_smooth n).differentiable (by simp) z)
      ((hU i).differentiable (by norm_num) z) j
  let L (i j : ι) (z : V ι) := K * ‖U i z‖ + ‖partialD j (U i) z‖
  have hL (i j : ι) (z : V ι) : 0 ≤ L i j z :=
    add_nonneg (mul_nonneg hK.le (norm_nonneg _)) (norm_nonneg _)
  have hLp (i j : ι) : MemLp (L i j) 2 p :=
    (((hL2 i).norm).const_mul K).add (hD2 i j).norm
  have hT1 (n : ℕ) (i j : ι) (z : V ι) : ‖partialD j (T n i) z‖ ≤ L i j z := by
    rw [hProd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    unfold L
    apply add_le_add (mul_le_mul_of_nonneg_right (hCD n j z) (norm_nonneg _))
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (hC0 n z) (norm_nonneg (partialD j (U i) z)))
  have hEventually (z : V ι) : ∀ᶠ n in atTop, (∀ i, T n i z = U i z) ∧
      (∀ i j, partialD j (T n i) z = partialD j (U i) z) := by
    filter_upwards [χ_approx z] with n hn
    have hcz : C n z = 1 := hn.1
    have hcd (j : ι) : partialD j (C n) z = 0 := by
      change fderiv ℝ (C n) z (basisDir j) = 0
      rw [show fderiv ℝ (C n) z = 0 from hn.2,zero_apply]
    exact ⟨fun i => by simp [T,hcz], fun i j => by rw [hProd,hcz,hcd,zero_mul,zero_add,one_mul]⟩
  let D := fun z : V ι => ∑ i, (‖partialD i W z * U i z‖ + L i i z)
  have hD : MemLp D 2 p :=
    memLp_finsetSum univ (fun i _ => (hWork i).norm.add (hLp i i))
  have hDpos (z : V ι) : 0 ≤ D z :=
    sum_nonneg (fun i _ => add_nonneg (norm_nonneg _) (hL i i z))
  have hDiv (n : ℕ) (z : V ι) : ‖divergence W (T n) z‖ ≤ D z := by
    apply (norm_sum_le univ _).trans
    apply sum_le_sum
    intro i _
    unfold adjoint
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ?_ (hT1 n i i z)
    change ‖partialD i W z * (C n z * U i z)‖ ≤ _
    rw [show partialD i W z * (C n z * U i z) =
      C n z * (partialD i W z * U i z) by ring, norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hC0 n z) (norm_nonneg (partialD i W z * U i z))
  have hLHS : Tendsto (fun n => ∫ z, (divergence W (T n) z)^2 ∂p) atTop
      (𝓝 (∫ z, (divergence W U z)^2 ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => D z^2)
    · intro n
      have hA (i : ι) : Continuous (adjoint W i (T n i)) :=
        (((partial_contDiff (k:=1) hW i).continuous).mul (hT n i).continuous).sub
          ((partial_contDiff (k:=1) (hT n i) i).continuous)
      exact ((continuous_finsetSum univ (fun i _ => hA i)).pow 2).aestronglyMeasurable
    · have hb := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
      simpa only [Real.norm_of_nonneg (hDpos _)] using hb
    · intro n
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hn := hDiv n z
        rw [Real.norm_eq_abs] at hn
        nlinarith [sq_abs (divergence W (T n) z),mul_nonneg
          (sub_nonneg.mpr hn) (add_nonneg (hDpos z) (abs_nonneg (divergence W (T n) z)))]
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        unfold divergence adjoint
        simp only [hn.1,hn.2]
  have hHessTerm (i j : ι) : Tendsto
      (fun n => ∫ z, T n i z*(partialD i (partialD j W) z*T n j z) ∂p) atTop
      (𝓝 (∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂p)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun z => ‖U i z * (partialD i (partialD j W) z * U j z)‖)
    · intro n
      have hWW : Continuous (partialD i (partialD j W)) :=
        (partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous
      exact ((hT n i).continuous.mul (hWW.mul (hT n j).continuous)).aestronglyMeasurable
    · exact (hHess i j).norm
    · intro n
      exact ae_of_all _ fun z => by
        change ‖(C n z * U i z) * (partialD i (partialD j W) z * (C n z * U j z))‖ ≤ _
        rw [show (C n z * U i z) * (partialD i (partialD j W) z * (C n z * U j z)) =
          (C n z * C n z) * (U i z * (partialD i (partialD j W) z * U j z)) by ring,
          norm_mul (C n z * C n z), norm_mul (C n z)]
        have hh : ‖C n z‖ * ‖C n z‖ ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hC0 n z) (hC0 n z) (norm_nonneg _) zero_le_one
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh
          (norm_nonneg (U i z * (partialD i (partialD j W) z * U j z)))
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        simp only [hn.1]
  have hDerTerm (i j : ι) : Tendsto
      (fun n => ∫ z, partialD j (T n i) z * partialD i (T n j) z ∂p) atTop
      (𝓝 (∫ z, partialD j (U i) z * partialD i (U j) z ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => L i j z * L j i z)
    · intro n
      exact (((partial_contDiff (k:=1) (hT n i) j).continuous).mul
        ((partial_contDiff (k:=1) (hT n j) i).continuous)).aestronglyMeasurable
    · exact (hLp i j).integrable_mul (hLp j i)
    · intro n
      exact ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul (hT1 n i j z) (hT1 n j i z) (norm_nonneg _) (hL i j z)
    · exact ae_of_all _ fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hEventually z] with n hn
        simp only [hn.2]
  have hRHS := (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => tendsto_finsetSum (Finset.univ : Finset ι) (fun j _ => hHessTerm i j))).add
      (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => tendsto_finsetSum (Finset.univ : Finset ι) (fun j _ => hDerTerm i j)))
  apply tendsto_nhds_unique hLHS
  refine hRHS.congr' (Eventually.of_forall fun n => ?_)
  have h := weighted_row_bochner_eq W hW hZ (T n) (hT n) (hTc n)
  simpa only [Finset.sum_add_distrib] using h.symm

theorem weighted_matrix_bochner_trace_energy {σ : Type*} [Fintype σ]
    (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : σ → ι → V ι → ℝ) (hU : ∀ k i, ContDiff ℝ 2 (U k i))
    (hL2 : ∀ k i, MemLp (U k i) 2 (gibbs W))
    (hD2 : ∀ k i j, MemLp (partialD j (U k i)) 2 (gibbs W))
    (hWork : ∀ k i, MemLp (fun z => partialD i W z * U k i z) 2 (gibbs W))
    (hHess : ∀ k i j, Integrable
      (fun z => U k i z * (partialD i (partialD j W) z * U k j z)) (gibbs W)) :
    (∑ k, ∫ z, (divergence W (U k) z)^2 ∂gibbs W) =
      ∑ k, ((∑ i, ∑ j, ∫ z, U k i z*(partialD i (partialD j W) z*U k j z) ∂gibbs W) +
        ∑ i, ∑ j, ∫ z, partialD j (U k i) z * partialD i (U k j) z ∂gibbs W) := by
  exact sum_congr rfl fun k _ => weighted_row_bochner_trace_energy W hW hZ
    (U k) (hU k) (hL2 k) (hD2 k) (hWork k) (hHess k)

/-- The signed trace is bounded by the Hilbert–Schmidt square under the
same natural weighted row energies, without compact support. -/
theorem weighted_matrix_bochner_energy_le {σ : Type*} [Fintype σ]
    (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : σ → ι → V ι → ℝ) (hU : ∀ k i, ContDiff ℝ 2 (U k i))
    (hL2 : ∀ k i, MemLp (U k i) 2 (gibbs W))
    (hD2 : ∀ k i j, MemLp (partialD j (U k i)) 2 (gibbs W))
    (hWork : ∀ k i, MemLp (fun z => partialD i W z * U k i z) 2 (gibbs W))
    (hHess : ∀ k i j, Integrable
      (fun z => U k i z * (partialD i (partialD j W) z * U k j z)) (gibbs W)) :
    (∑ k, ∫ z, (divergence W (U k) z)^2 ∂gibbs W) ≤
      ∑ k, ((∑ i, ∑ j, ∫ z, U k i z*(partialD i (partialD j W) z*U k j z) ∂gibbs W) +
        ∑ i, ∑ j, ∫ z, (partialD j (U k i) z)^2 ∂gibbs W) := by
  rw [weighted_matrix_bochner_trace_energy W hW hZ U hU hL2 hD2 hWork hHess]
  apply sum_le_sum
  intro k _
  refine add_le_add le_rfl ?_
  let p := gibbs W
  let D := fun i j : ι => partialD j (U k i)
  have hD (i j : ι) : MemLp (D i j) 2 p := hD2 k i j
  have hS (i j : ι) : Integrable (fun z => (D i j z)^2) p := (hD i j).integrable_sq
  let R := fun i j : ι => ∫ z, (D i j z)^2 ∂p
  have hPoint (i j : ι) : 2*(∫ z, D i j z*D j i z ∂p) ≤ R i j+R j i := by
    dsimp only [R]
    rw [← integral_const_mul, ← integral_add (hS i j) (hS j i)]
    apply integral_mono (((hD i j).integrable_mul (hD j i)).const_mul 2) ((hS i j).add (hS j i))
    intro z
    change 2*(D i j z*D j i z) ≤ (D i j z)^2+(D j i z)^2
    nlinarith [sq_nonneg (D i j z-D j i z)]
  have h := sum_le_sum (s:=Finset.univ) (fun i _ =>
    sum_le_sum (s:=Finset.univ) (fun j _ => hPoint i j))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show (∑ i : ι, ∑ j : ι, R j i) = ∑ i : ι, ∑ j : ι, R i j from sum_comm] at h
  change (∑ i : ι, ∑ j : ι, ∫ z, D i j z * D j i z ∂p) ≤ ∑ i : ι, ∑ j : ι, R i j
  linarith

end
end ColdStartV13.WeightedBochnerTraceEnergy
