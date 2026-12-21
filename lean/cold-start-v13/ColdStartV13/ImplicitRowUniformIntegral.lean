import ColdStartV13.ImplicitRowUniformLocal
import ColdStartV13.ImplicitRowIntegralMajorant

/-!
# Analytic continuum implicit coefficient bound in the H=aI reference

This is the geometry used in Appendix A’s Gaussian Sobolev
step. Exact local source tensors and actual signed integral
jet identity imply the manuscript majorant; no intermediate
series coefficient inequality is assumed.
-/

namespace ColdStartV13.ImplicitRowUniformIntegral

open Filter Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowAffinePush ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowUniformLocal ColdStartV13.ImplicitRowIntegralMajorant
open scoped ContDiff

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem affine_row_split (D : Ω→V ι→L[ℝ]V ι) (z : Ω→V ι)
    (hD : ∀ t,‖D t‖≤1) (x : V ι) (t : Ω) :
    allSplits (coeffTensor (dJet (fun y s=>D s y+z s) x t 1)) 1 := by
  have h := first_coeff_allSplits (D t)
  have he : dJet (fun y s=>D s y+z s) x t 1 =
      (continuousMultilinearCurryFin1 ℝ (V ι) (V ι)).symm (D t) := by
    ext1 v
    rw [continuousMultilinearCurryFin1_symm_apply]
    exact affine_jet_one_apply (D t) (z t) x v
  rw [he]
  intro m hm hn u v
  exact (h m hm hn u v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD t) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))

omit [MeasurableSpace Ω] in
theorem affine_row_push_energy (D : Ω→V ι→L[ℝ]V ι) (z : Ω→V ι)
    (hD : ∀ t,‖D t‖≤1) (x : V ι) {n : ℕ}
    (γ : Composition n) (s : Fin γ.length) (e : Fin (γ.blocks.get s)≃PUnit.{1})
    (t : Ω) (w : ι→ℝ) :
    energy (affinePush e (childCoeff γ.blocks
      (fun p=>dJet (fun y j=>D j y+z j) x t (γ.blocks.get p)) s) w)≤energy w := by
  unfold childCoeff dJet
  rw [affinePush_actual_jet]
  have h := (D t).le_opNorm (WithLp.toLp 2 w)
  have h1 := h.trans (mul_le_mul_of_nonneg_right (hD t) (norm_nonneg _))
  rw [one_mul,← sqrt_energy_eq_norm,← sqrt_energy_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  simpa only [Real.sq_sqrt (energy_nonneg _)] using h2

set_option maxHeartbeats 550000 in
/-- Exact normalized continuum bound under the manuscript row
mass, affine derivative, and local normalized force coefficient
bounds, in H=aI reference. -/
theorem actual_integral_euclidean_rows (A : Ω→Ω→ℝ) (f : Ω→V ι→V ι)
    (Y : V ι→Ω→V ι) (hY : ∀ t,ContDiff ℝ ω (fun y=>Y y t))
    (D : Ω→V ι→L[ℝ]V ι) (z : Ω→V ι) (hD : ∀ t,‖D t‖≤1)
    (x : V ι) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hα : a*L≤1/8)
    (hA : ∀ i,Integrable (fun t=>|A i t|) μ) (hrow : ∀ i,(∫ t,|A i t| ∂μ)≤L)
    (hForce : ∀ j k, 0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    (hDbd : ∀ n, ∃ D' : ℝ,0≤D' ∧ ∀ i,hsNorm (rowTensor Y (fun y s=>D s y+z s) x n i)≤D')
    (hi : ∀ i n (γ : Composition n) w,Integrable (fun t=>A i t * orderedTensor f Y x t γ w) μ)
    (hJet : ∀ i n,rowTensor Y (fun y s=>D s y+z s) x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor μ (A i) (fun t=>orderedTensor f Y x t γ))))
    {k : ℕ} (hk : 0<k) :
    (a*L)*(8:ℝ)^k ∈ budgetSet (rowTensor Y (fun y s=>D s y+z s) x k)
      (fun _ w=>Real.sqrt (energy w)) := by
  let d := fun y s=>D s y+z s
  have hdc (j : Ω) : ContDiff ℝ ω (fun y=>d y j) := (D j).contDiff.add contDiff_const
  have hz (j : Ω) (n : ℕ) (hn : 1<n) : dJet d x j n=0 := affine_jet_higher_zero (D j) (z j) x n hn
  apply actual_integral_normalized_row_bound A f Y d x ha hL hα hA hrow energy energy_nonneg
    (m:=1) zero_lt_one (fun w=>by rw [one_mul]) hDbd hi hJet _ hk
  intro c n hn hc
  obtain ⟨hb,hloc⟩ := ordered_uniform_controls f Y d hY hdc x ha hForce
    (affine_row_split D z hD x) hz (affine_row_push_energy D z hD x) c hn hc
  refine ⟨fun _ _ _ w=>energy w,hb,fun _ _ w=>Eventually.of_forall (fun _=>energy_nonneg w),
    fun _ _ _=>aemeasurable_const,fun i _ _ w=>(hA i).mul_const _,?_ ,
    fun γ=>Eventually.of_forall (fun t=>(hloc t γ).1),
    fun γ s w=>Eventually.of_forall (fun t=>(hloc t γ).2 s w)⟩
  intro i γ s w
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hrow i) (energy_nonneg w)

end
end ColdStartV13.ImplicitRowUniformIntegral
