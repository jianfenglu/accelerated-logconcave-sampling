import ColdStartV13.QuadratureError
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted least-squares stability for v13 §4

The actual Fejér weights define a map to a finite real Hilbert space
by multiplying each data coordinate by the square root of its mass.
Project onto the images of polynomials of degree < M, and choose a
preimage polynomial. Projection minimality proves its weighted
least-squares property. Norm contraction and exactness on squares
then prove the manuscript's normalized L² stability.

The pointwise bounds for scalar and finite-dimensional vector primitives
follow separately, including the fit's exact weighted constant moment. This file proves no approximation rate,
derivative estimate, or running time for the implementation.
-/

namespace ColdStartV13.QuadratureFit

open ColdStartV13.Quadrature ColdStartV13.QuadratureExact ColdStartV13.QuadratureError
open Finset Polynomial MeasureTheory

noncomputable section

abbrev Grid (n : ℕ) := Fin (order n + 1)
abbrev WeightedSpace (n : ℕ) := EuclideanSpace ℝ (Grid n)

def samples {n : ℕ} (p : ℝ[X]) (i : Grid n) : ℝ :=
  p.eval (node (order n) i)

def pack (n : ℕ) (h : Grid n → ℝ) : WeightedSpace n :=
  WithLp.toLp 2 (fun i => Real.sqrt (fejer n i) * h i)

def sampleEnergy (n : ℕ) (h : Grid n → ℝ) : ℝ :=
  ∑ i : Grid n, fejer n i * (h i)^2

def sampleLoss (n : ℕ) (h : Grid n → ℝ) (p : ℝ[X]) : ℝ :=
  sampleEnergy n (fun i => h i - samples p i)

theorem pack_sub {n : ℕ} (h g : Grid n → ℝ) :
    pack n (fun i => h i - g i) = pack n h - pack n g := by
  ext i
  simp [pack, mul_sub]

theorem pack_norm_sq {n : ℕ} (h : Grid n → ℝ) :
    ‖pack n h‖^2 = sampleEnergy n h := by
  rw [EuclideanSpace.real_norm_sq_eq, sampleEnergy]
  refine sum_congr rfl fun i _ => ?_
  change (Real.sqrt (fejer n i) * h i)^2 = _
  rw [mul_pow, Real.sq_sqrt (fejer_bounds n i).1]

def weightedEval (n : ℕ) : ℝ[X] →ₗ[ℝ] WeightedSpace n where
  toFun p := pack n (samples p)
  map_add' p q := by
    ext i
    simp [pack, samples, mul_add]
  map_smul' r p := by
    ext i
    simp [pack, samples, smul_eq_mul, mul_left_comm]

theorem pack_sub_weightedEval_norm_sq {n : ℕ} (h : Grid n → ℝ) (p : ℝ[X]) :
    ‖pack n h - weightedEval n p‖^2 = sampleLoss n h p := by
  change ‖pack n h - pack n (samples p)‖^2 = _
  rw [← pack_sub, pack_norm_sq, sampleLoss]

def fitSubspace (n M : ℕ) : Submodule ℝ (WeightedSpace n) :=
  (degreeLT ℝ M).map (weightedEval n)

local instance (n M : ℕ) : CompleteSpace (fitSubspace n M) :=
  FiniteDimensional.complete ℝ (fitSubspace n M)

theorem exists_weightedFit (n M : ℕ) (h : Grid n → ℝ) :
    ∃ p ∈ degreeLT ℝ M,
      weightedEval n p = (fitSubspace n M).starProjection (pack n h) := by
  have hh : (fitSubspace n M).starProjection (pack n h) ∈ fitSubspace n M := by
    rw [Submodule.starProjection_apply]
    exact ((fitSubspace n M).orthogonalProjectionOnto (pack n h)).property
  exact Submodule.mem_map.mp hh

def weightedFit (n M : ℕ) (h : Grid n → ℝ) : ℝ[X] :=
  (exists_weightedFit n M h).choose

theorem weightedFit_mem (n M : ℕ) (h : Grid n → ℝ) :
    weightedFit n M h ∈ degreeLT ℝ M := (exists_weightedFit n M h).choose_spec.1

theorem eval_weightedFit (n M : ℕ) (h : Grid n → ℝ) :
    weightedEval n (weightedFit n M h) = (fitSubspace n M).starProjection (pack n h) :=
  (exists_weightedFit n M h).choose_spec.2

/-- The selected polynomial minimizes the actual Fejér-weighted square loss
among all polynomials in the prescribed degree range. -/
theorem weightedFit_minimal {n M : ℕ} (h : Grid n → ℝ) (q : ℝ[X])
    (hq : q ∈ degreeLT ℝ M) :
    sampleLoss n h (weightedFit n M h) ≤ sampleLoss n h q := by
  let K := fitSubspace n M
  let v := pack n h
  let z : K := ⟨weightedEval n q, Submodule.mem_map.mpr ⟨q,hq,rfl⟩⟩
  have hmin : ‖v - K.starProjection v‖ ≤ ‖v - weightedEval n q‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, fun w ⟨x, hx⟩ => hx ▸ norm_nonneg _⟩ z
  rw [← pack_sub_weightedEval_norm_sq, ← pack_sub_weightedEval_norm_sq, eval_weightedFit]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hmin

/-- Stability in the discrete Hilbert norm, deduced rather than assumed. -/
theorem weightedFit_discrete_stability {n M : ℕ} (h : Grid n → ℝ) :
    sampleEnergy n (samples (weightedFit n M h)) ≤ sampleEnergy n h := by
  rw [← pack_norm_sq, ← pack_norm_sq]
  change ‖weightedEval n (weightedFit n M h)‖^2 ≤ ‖pack n h‖^2
  rw [eval_weightedFit]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((fitSubspace n M).norm_starProjection_apply_le (pack n h))

theorem sampleEnergy_poly_eq_integral {n M : ℕ} (p : ℝ[X])
    (hM : 2 ≤ M) (horder : order n = M^2) (hp : p ∈ degreeLT ℝ M) :
    sampleEnergy n (samples p) = ∫ x in (0 : ℝ)..1, (p.eval x)^2 := by
  have hdeg : p.natDegree < M := by
    by_cases hz : p = 0
    · simpa [hz] using (show 0 < M by omega)
    · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hp)
  unfold sampleEnergy samples
  rw [Fin.sum_univ_eq_sum_range (fun i => fejer n i * (p.eval (node (order n) i))^2)]
  exact fejer_integral_eval_sq_for_fit p hM horder hdeg

/-- This is the manuscript's L² bound for the fitted polynomial after
normalizing the interval to [0,1]. -/
theorem weightedFit_L2_stability {n M : ℕ} (h : Grid n → ℝ)
    (hM : 2 ≤ M) (horder : order n = M^2) :
    (∫ x in (0 : ℝ)..1, ((weightedFit n M h).eval x)^2) ≤ sampleEnergy n h := by
  rw [← sampleEnergy_poly_eq_integral (weightedFit n M h) hM horder (weightedFit_mem n M h)]
  exact weightedFit_discrete_stability h

private theorem pack_inner {n : ℕ} (h g : Grid n → ℝ) :
    inner ℝ (pack n h) (pack n g) = ∑ i : Grid n, fejer n i * h i * g i := by
  unfold pack
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct
  simp only [Pi.star_apply, star_trivial]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (Real.sqrt (fejer n i))^2 * h i * g i := by ring
    _ = _ := by rw [Real.sq_sqrt (fejer_bounds n i).1]

/-- Weighted normal equations derived from Hilbert-space orthogonality. -/
theorem weightedFit_normal {n M : ℕ} (h : Grid n → ℝ) (q : ℝ[X])
    (hq : q ∈ degreeLT ℝ M) :
    (∑ i : Grid n, fejer n i * (h i - samples (weightedFit n M h) i) * samples q i) = 0 := by
  have hmem : weightedEval n q ∈ fitSubspace n M :=
    Submodule.mem_map.mpr ⟨q, hq, rfl⟩
  have ho := Submodule.starProjection_inner_eq_zero (pack n h) (weightedEval n q) hmem
  rw [← eval_weightedFit n M h] at ho
  change inner ℝ (pack n h - pack n (samples (weightedFit n M h))) (pack n (samples q)) = 0 at ho
  rw [← pack_sub, pack_inner] at ho
  exact ho

theorem weightedFit_energy_decomposition {n M : ℕ} (h : Grid n → ℝ) :
    sampleEnergy n h =
      sampleEnergy n (samples (weightedFit n M h)) + sampleLoss n h (weightedFit n M h) := by
  rw [← pack_norm_sq, ← pack_norm_sq, ← pack_sub_weightedEval_norm_sq]
  change ‖pack n h‖^2 =
    ‖weightedEval n (weightedFit n M h)‖^2 + ‖pack n h - weightedEval n (weightedFit n M h)‖^2
  rw [eval_weightedFit]
  rw [← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection _ _

/-- Orthogonality to constants gives the exact weighted mean identity. -/
theorem weightedFit_preserves_mean {n M : ℕ} (h : Grid n → ℝ) (hM : 0 < M) :
    (∑ i : Grid n, fejer n i * samples (weightedFit n M h) i) =
      ∑ i : Grid n, fejer n i * h i := by
  have hq : (1 : ℝ[X]) ∈ degreeLT ℝ M := by
    rw [mem_degreeLT, degree_one]
    exact WithBot.coe_lt_coe.mpr hM
  have hn := weightedFit_normal h 1 hq
  simp only [samples, eval_one, mul_one, mul_sub, sum_sub_distrib] at hn
  exact (sub_eq_zero.mp hn).symm

/-- The value of the full-interval primitive is the weighted mean of the
data, by exact integration of the fitted polynomial. -/
theorem weightedFit_integral_mean {n M : ℕ} (h : Grid n → ℝ)
    (hM : 2 ≤ M) (horder : order n = M^2) :
    (∫ x in (0 : ℝ)..1, (weightedFit n M h).eval x) =
      ∑ i : Grid n, fejer n i * h i := by
  let p := weightedFit n M h
  have hm : M ≤ order n := by
    rw [horder, pow_two]
    exact (show M = 1 * M by simp).le.trans (Nat.mul_le_mul_right M (by omega))
  have hp : p.natDegree < M := by
    by_cases hz : p = 0
    · simpa [hz] using (show 0 < M by omega)
    · exact (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp (weightedFit_mem n M h))
  calc
    (∫ x in (0 : ℝ)..1, p.eval x) =
      ∑ i ∈ range (order n + 1), fejer n i * p.eval (node (order n) i) :=
        (fejer_exact p (hp.trans_le hm)).symm
    _ = ∑ i : Grid n, fejer n i * samples p i :=
      (Fin.sum_univ_eq_sum_range (fun i => fejer n i * p.eval (node (order n) i)) _).symm
    _ = _ := weightedFit_preserves_mean h (by omega : 0 < M)

/-- Cauchy--Schwarz on an interval, obtained by integrating the
nonnegative square after subtracting the mean. -/
theorem integral_sq_le_length_mul_integral_sq
    (f : ℝ → ℝ) (hf : Continuous f) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x in (0 : ℝ)..v, f x)^2 ≤ v * (∫ x in (0 : ℝ)..v, (f x)^2) := by
  rcases hv.eq_or_lt with he | hpos
  · subst v
    simp
  let J := ∫ x in (0 : ℝ)..v, f x
  let A := ∫ x in (0 : ℝ)..v, (f x)^2
  let μ := J/v
  have hμ : v*μ = J := by
    dsimp [μ]
    rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hv
    (fun x => sq_nonneg (f x - μ))
  have he (x : ℝ) : (f x - μ)^2 = (f x)^2 - (2*μ)*f x + μ^2 := by ring
  simp_rw [he] at h0
  have hA : IntervalIntegrable (fun x => (f x)^2) volume 0 v :=
    (hf.pow 2).intervalIntegrable _ _
  have hμf : IntervalIntegrable (fun x => (2*μ)*f x) volume 0 v :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hμ2 : IntervalIntegrable (fun _ : ℝ => μ^2) volume 0 v :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hA.sub hμf) hμ2, intervalIntegral.integral_sub hA hμf,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at h0
  change 0 ≤ A - (2*μ)*J + v*μ^2 at h0
  change J^2 ≤ v*A
  calc
    _ = v * ((2*μ)*J - v*μ^2) := by rw [← hμ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h0]) hv

/-- The normalized scalar primitive bound in (poly), for every readout
point in [0,1]. The input norm is exactly the discrete Fejér L² norm. -/
theorem weightedFit_primitive_stability {n M : ℕ} (h : Grid n → ℝ)
    (hM : 2 ≤ M) (horder : order n = M^2) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |∫ x in (0 : ℝ)..v, (weightedFit n M h).eval x| ≤ Real.sqrt (sampleEnergy n h) := by
  let f : ℝ → ℝ := fun x => (weightedFit n M h).eval x
  let J := ∫ x in (0 : ℝ)..v, f x
  let A := ∫ x in (0 : ℝ)..v, (f x)^2
  let F := ∫ x in (0 : ℝ)..1, (f x)^2
  have hf : Continuous f := Polynomial.continuous _
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hv0 (fun x => sq_nonneg (f x))
  have hB0 : 0 ≤ ∫ x in v..1, (f x)^2 :=
    intervalIntegral.integral_nonneg_of_forall hv1 (fun x => sq_nonneg (f x))
  have hadj : A + (∫ x in v..1, (f x)^2) = F :=
    intervalIntegral.integral_add_adjacent_intervals ((hf.pow 2).intervalIntegrable _ _)
      ((hf.pow 2).intervalIntegrable _ _)
  have hLe : F ≤ sampleEnergy n h := weightedFit_L2_stability h hM horder
  have hE : 0 ≤ sampleEnergy n h := by rw [← pack_norm_sq]; positivity
  have hJ : J^2 ≤ sampleEnergy n h := calc
    _ ≤ v*A := integral_sq_le_length_mul_integral_sq f hf hv0
    _ ≤ 1*A := mul_le_mul_of_nonneg_right hv1 hA0
    _ ≤ F := by linarith only [hadj,hB0]
    _ ≤ _ := hLe
  change |J| ≤ Real.sqrt (sampleEnergy n h)
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt hE]
  exact hJ

section Vector

variable {ι : Type*} [Fintype ι]

/-- A Euclidean-valued polynomial represented by its scalar coordinates. -/
def vectorPolyAt (P : ι → ℝ[X]) (x : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => (P j).eval x)

def vectorFit {n : ℕ} (M : ℕ) (h : Grid n → EuclideanSpace ℝ ι) (x : ℝ) :
    EuclideanSpace ℝ ι :=
  vectorPolyAt (fun j => weightedFit n M (fun i => h i j)) x

def vectorLoss {n : ℕ} (h : Grid n → EuclideanSpace ℝ ι) (g : ℝ → EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : Grid n, fejer n i * ‖h i - g (node (order n) i)‖^2

theorem vectorLoss_poly_eq_sum_coordinate {n : ℕ}
    (h : Grid n → EuclideanSpace ℝ ι) (P : ι → ℝ[X]) :
    vectorLoss h (vectorPolyAt P) = ∑ j, sampleLoss n (fun i => h i j) (P j) := by
  unfold vectorLoss
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Grid n, fejer n i * ∑ j, (h i j - samples (P j) i)^2) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  rfl

/-- The coordinatewise construction really is a least-squares fit for
the finite-dimensional Hilbert norm; this is not an assumed stability. -/
theorem vectorFit_minimal {n M : ℕ} (h : Grid n → EuclideanSpace ℝ ι) (P : ι → ℝ[X])
    (hP : ∀ j, P j ∈ degreeLT ℝ M) :
    vectorLoss h (vectorFit M h) ≤ vectorLoss h (vectorPolyAt P) := by
  unfold vectorFit
  rw [vectorLoss_poly_eq_sum_coordinate, vectorLoss_poly_eq_sum_coordinate]
  exact sum_le_sum (fun j _ => weightedFit_minimal (fun i => h i j) (P j) (hP j))

/-- The normalized L² bound for Euclidean-valued polynomial fits
(e.g. v13's vector forces). -/
theorem vectorFit_L2_stability {n M : ℕ} (h : Grid n → EuclideanSpace ℝ ι)
    (hM : 2 ≤ M) (horder : order n = M^2) :
    (∫ x in (0 : ℝ)..1, ‖vectorFit M h x‖^2) ≤ ∑ i : Grid n, fejer n i * ‖h i‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change (∫ x in (0 : ℝ)..1, ∑ j, ((weightedFit n M (fun i => h i j)).eval x)^2) ≤
    ∑ i : Grid n, fejer n i * ∑ j, (h i j)^2
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum (fun j _ => weightedFit_L2_stability (fun i => h i j) hM horder)
  · intro j _
    exact ((Polynomial.continuous _).pow 2).intervalIntegrable _ _

/-- The normalized form of v13 (poly) for the actual vector primitive. -/
theorem vectorFit_primitive_stability {n M : ℕ} (h : Grid n → EuclideanSpace ℝ ι)
    (hM : 2 ≤ M) (horder : order n = M^2) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖∫ x in (0 : ℝ)..v, vectorFit M h x‖ ≤
      Real.sqrt (∑ i : Grid n, fejer n i * ‖h i‖^2) := by
  let f := vectorFit M h
  have hf : Continuous f := (PiLp.continuous_toLp 2 fun _ : ι => ℝ).comp
    (continuous_pi fun j => Polynomial.continuous (weightedFit n M (fun i => h i j)))
  have hc (j : ι) : (∫ x in (0 : ℝ)..v, f x) j =
      ∫ x in (0 : ℝ)..v, (weightedFit n M (fun i => h i j)).eval x := by
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j).intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 v)).symm
  have hnorm : ‖∫ x in (0 : ℝ)..v, f x‖^2 ≤ ∑ i : Grid n, fejer n i * ‖h i‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hc]
    calc
      _ ≤ ∑ j, sampleEnergy n (fun i => h i j) := by
        apply sum_le_sum
        intro j _
        have hj := weightedFit_primitive_stability (fun i => h i j) hM horder hv0 hv1
        have h0 : 0 ≤ sampleEnergy n (fun i => h i j) := by rw [← pack_norm_sq]; positivity
        have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hj
        rwa [sq_abs, Real.sq_sqrt h0] at hsq
      _ = _ := by
        simp_rw [EuclideanSpace.real_norm_sq_eq, sampleEnergy, mul_sum]
        rw [sum_comm]
  have hE : 0 ≤ ∑ i : Grid n, fejer n i * ‖h i‖^2 := sum_nonneg
    (fun i _ => mul_nonneg (fejer_bounds n i).1 (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hE]
  exact hnorm

end Vector

end

end ColdStartV13.QuadratureFit
