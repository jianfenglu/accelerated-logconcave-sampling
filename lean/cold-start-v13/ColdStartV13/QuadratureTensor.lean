import ColdStartV13.QuadratureReconstruct
import Mathlib.Tactic.Abel

/-!
# Appendix A transfer on the actual local cosine cube

The discrete cosine kernel interpolates, not an arbitrary tensor
operator. Pure one-coordinate derivative chains certify approximation
in each slice. The differentiated-coordinate comparison does not take
mixed derivative certificates. Norms may be those of a real Banach
space, in particular the manuscript's row L² norm.
-/

namespace ColdStartV13.QuadratureTensor

open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureReconstruct
open Finset Set

noncomputable section

abbrev unit := QuadratureTail.unitInterval

private theorem endpoint_nonneg (p i : ℕ) : 0 ≤ endpointFactor p i := by
  unfold endpointFactor
  split <;> positivity

private theorem endpoint_pos (p i : ℕ) : 0 < endpointFactor p i := by
  unfold endpointFactor
  split <;> positivity

private theorem endpoint_sum (p : ℕ) (hp : 0 < p) :
    ∑ i ∈ Finset.range (p+1), endpointFactor p i = (p : ℝ) := by
  simpa only [trapezoid, mul_one] using trapezoid_one hp

private theorem node_unit (p i : ℕ) : node p i ∈ unit := by
  exact ⟨by unfold node; linarith [Real.cos_le_one (angle p i)],
    by unfold node; linarith [Real.neg_one_le_cos (angle p i)]⟩

private theorem mode_grid (p j i : ℕ) :
    mode j (node p i) = Real.cos ((j : ℝ)*angle p i) := by
  rw [mode, node, show 1-2*((1-Real.cos (angle p i))/2) = Real.cos (angle p i) by ring,
    Polynomial.Chebyshev.T_real_cos]
  norm_cast

private theorem cos_grid_symm (p j i : ℕ) :
    Real.cos ((j : ℝ)*angle p i) = Real.cos ((i : ℝ)*angle p j) := by
  unfold angle
  congr 1
  ring

private theorem gram_norm_reciprocal {p j : ℕ} (hp : 0 < p) (hj : j ≤ p) :
    (2*endpointFactor p j/(p : ℝ)) *
      trapezoid p (fun i => Real.cos ((j : ℝ)*angle p i)^2) = 1 := by
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [cos_mode_norm_sq hp hj]
  unfold endpointFactor
  split <;> field_simp [hpr]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Readout of the DCT-I polynomial with arbitrary mode evaluations.
Using mode slopes instead of mode values gives the actual derivative. -/
def gridRead (p : ℕ) (read : ℕ → ℝ) (f : ℝ → E) : E :=
  ∑ j ∈ Finset.range (p+1), read j • ((2*endpointFactor p j/(p : ℝ)) •
    (∑ i ∈ Finset.range (p+1),
      (endpointFactor p i * Real.cos ((j : ℝ)*angle p i)) • f (node p i)))

def interpolate (p : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  gridRead p (fun j => mode j x) f

def interpolateSlope (p : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  gridRead p (fun j => modeSlope j x) f

theorem gridRead_sub (p : ℕ) (read : ℕ → ℝ) (f g : ℝ → E) :
    gridRead p read (fun x => f x - g x) = gridRead p read f - gridRead p read g := by
  simp only [gridRead, smul_sub, sum_sub_distrib]

private theorem gridRead_sum {ι : Type*} (s : Finset ι) (p : ℕ) (read : ℕ → ℝ)
    (f : ι → ℝ → E) :
    gridRead p read (fun x => ∑ k ∈ s, f k x) =
      ∑ k ∈ s, gridRead p read (f k) := by
  simp only [gridRead, smul_sum]
  simp_rw [Finset.sum_comm (t := s)]

private theorem cosineCoeff_grid_mode {p j k : ℕ} (hp : 0 < p) (hj : j ≤ p)
    (hk : k ≤ p) (a : E) :
    (2*endpointFactor p j/(p : ℝ)) •
      (∑ i ∈ Finset.range (p+1), (endpointFactor p i * Real.cos ((j : ℝ)*angle p i)) •
        (mode k (node p i) • a)) = if j=k then a else 0 := by
  simp_rw [mode_grid, smul_smul, mul_assoc, ← Finset.sum_smul]
  rw [smul_smul]
  change ((2*endpointFactor p j/(p : ℝ)) * trapezoid p
    (fun i => Real.cos ((j : ℝ)*angle p i) * Real.cos ((k : ℝ)*angle p i))) • a = _
  by_cases h : j=k
  · subst k
    simp_rw [← pow_two]
    rw [gram_norm_reciprocal hp hj, one_smul]
    simp
  · rw [cos_mode_ortho hj hk h, mul_zero, zero_smul, ite_eq_right h]

/-- The actual trigonometric interpolant reproduces each polynomial
of the needed degree, including its chosen derivative readout. -/
theorem gridRead_partialModes {p M : ℕ} (hp : 0 < p) (hM : M ≤ p+1)
    (read : ℕ → ℝ) (a : ℕ → E) :
    gridRead p read (fun x => ∑ k ∈ Finset.range M, mode k x • a k) =
      ∑ k ∈ Finset.range M, read k • a k := by
  classical
  rw [gridRead_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ p := by
    have h := mem_range.mp hk
    omega
  calc
    _ = ∑ j ∈ Finset.range (p+1), read j • (if j=k then a k else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [cosineCoeff_grid_mode hp (Nat.le_of_lt_succ (mem_range.mp hj)) hk']
    _ = _ := by
      simp [smul_ite, mem_range.mpr (Nat.lt_succ_of_le hk')]

private def gridWeight (p : ℕ) (read : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (p+1), read j * ((2*endpointFactor p j/(p : ℝ)) *
    (endpointFactor p i * Real.cos ((j : ℝ)*angle p i)))

private theorem gridRead_by_node (p : ℕ) (read : ℕ → ℝ) (f : ℝ → E) :
    gridRead p read f = ∑ i ∈ Finset.range (p+1), gridWeight p read i • f (node p i) := by
  simp only [gridRead, gridWeight, smul_sum, smul_smul, sum_smul]
  exact sum_comm

/-- The three-axis projection can be ordered with the differentiated
axis on the outside. This identity is for the actual finite operators. -/
theorem gridRead_comm (p q : ℕ) (readP readQ : ℕ → ℝ) (f : ℝ → ℝ → E) :
    gridRead p readP (fun x => gridRead q readQ (fun y => f x y)) =
      gridRead q readQ (fun y => gridRead p readP (fun x => f x y)) := by
  simp_rw [gridRead_by_node, smul_sum, smul_smul]
  rw [sum_comm]
  congr 1
  funext j
  congr 1
  funext i
  rw [mul_comm]

private theorem kernel_read {p : ℕ} (hp : 0 < p) (i k : ℕ) (hi : i ≤ p) (hk : k ≤ p) :
    gridWeight p (fun j => Real.cos ((j : ℝ)*angle p k)) i =
      if i = k then 1 else 0 := by
  unfold gridWeight
  let c := fun (m : ℕ) (j : ℕ) => Real.cos ((m : ℝ)*angle p j)
  calc
    _ = (2*endpointFactor p i/(p : ℝ)) * trapezoid p (fun j => c i j * c k j) := by
      rw [trapezoid, mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      dsimp only
      rw [cos_grid_symm p j k, cos_grid_symm p j i]
      dsimp [c]
      ring
    _ = _ := by
      by_cases h : i=k
      · subst k
        simp_rw [c, ← pow_two]
        rw [gram_norm_reciprocal hp hi]
        simp
      · dsimp [c]
        rw [cos_mode_ortho hi hk h, mul_zero, ite_eq_right h]

/-- At every cosine node, the concrete DCT-I expression returns the
supplied row exactly. In particular it is the specified interpolant. -/
theorem interpolate_at_node {p k : ℕ} (hp : 0 < p) (hk : k ≤ p) (f : ℝ → E) :
    interpolate p f (node p k) = f (node p k) := by
  classical
  rw [interpolate, gridRead_by_node]
  simp_rw [mode_grid]
  calc
    _ = ∑ i ∈ Finset.range (p+1), (if i = k then (1 : ℝ) else 0) • f (node p i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [kernel_read hp _ _ (Nat.le_of_lt_succ (mem_range.mp hi)) hk]
    _ = _ := by simp [ite_smul, mem_range.mpr (Nat.lt_succ_of_le hk)]

private theorem gridRead_norm {p : ℕ} (hp : 0 < p) (read : ℕ → ℝ)
    (f : ℝ → E) {U H : ℝ} (hU : 0 ≤ U) (_hH : 0 ≤ H)
    (hr : ∀ j ≤ p, |read j| ≤ U) (hf : ∀ i ≤ p, ‖f (node p i)‖ ≤ H) :
    ‖gridRead p read f‖ ≤ U * (2*(p : ℝ)*H) := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hinner (j : ℕ) : ‖∑ i ∈ Finset.range (p+1),
      (endpointFactor p i * Real.cos ((j : ℝ)*angle p i)) • f (node p i)‖ ≤ (p : ℝ)*H := calc
    _ ≤ ∑ i ∈ Finset.range (p+1),
        ‖(endpointFactor p i * Real.cos ((j : ℝ)*angle p i)) • f (node p i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (p+1), endpointFactor p i * H := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (endpoint_nonneg p i)]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (endpoint_nonneg p i)
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        (hf i (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by rw [← sum_mul, endpoint_sum p hp]
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1), ‖read j • ((2*endpointFactor p j/(p : ℝ)) •
        (∑ i ∈ Finset.range (p+1),
          (endpointFactor p i * Real.cos ((j : ℝ)*angle p i)) • f (node p i)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (p+1), U * ((2*H)*endpointFactor p j) := by
      refine sum_le_sum fun j hj => ?_
      have hC : 0 ≤ 2*endpointFactor p j/(p : ℝ) :=
        div_nonneg (mul_nonneg (by norm_num) (endpoint_nonneg p j)) hpr.le
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC]
      have he : (2*endpointFactor p j/(p : ℝ)) * ((p : ℝ)*H) = (2*H)*endpointFactor p j := by
        field_simp [hpr.ne']
      rw [← he]
      exact mul_le_mul (hr j (Nat.le_of_lt_succ (mem_range.mp hj)))
        (mul_le_mul_of_nonneg_left (hinner j) hC) (by positivity) hU
    _ = _ := by rw [← mul_sum, ← mul_sum, endpoint_sum p hp]; ring

/-- Polynomial-in-order sup stability, sufficient to preserve the
Appendix A negligible error rates. -/
theorem interpolate_norm {p : ℕ} (hp : 0 < p) (f : ℝ → E) {H x : ℝ}
    (hH : 0 ≤ H) (hx : x ∈ unit) (hf : ∀ i ≤ p, ‖f (node p i)‖ ≤ H) :
    ‖interpolate p f x‖ ≤ (2*(p : ℝ))*H := by
  simpa only [interpolate, one_mul, mul_assoc] using
    gridRead_norm hp (fun j => mode j x) f (by norm_num : 0 ≤ (1 : ℝ)) hH
      (fun j _ => abs_mode_le_one j hx) hf

theorem interpolateSlope_norm {p : ℕ} (hp : 0 < p) (f : ℝ → E) {H x : ℝ}
    (hH : 0 ≤ H) (hx : x ∈ unit) (hf : ∀ i ≤ p, ‖f (node p i)‖ ≤ H) :
    ‖interpolateSlope p f x‖ ≤ (4*(p : ℝ)^3)*H := by
  have h := gridRead_norm hp (fun j => modeSlope j x) f (by positivity : 0 ≤ 2*(p : ℝ)^2) hH
    (fun j hj => (abs_modeSlope_le j hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) (by exact_mod_cast hj) 2) (by norm_num))) hf
  unfold interpolateSlope
  convert h using 1
  ring

/-- The derivative readout really is the pointwise derivative of the
finite cosine interpolant. -/
theorem interpolate_hasDerivAt (p : ℕ) (f : ℝ → E) (x : ℝ) :
    HasDerivAt (interpolate p f) (interpolateSlope p f x) x := by
  unfold interpolate interpolateSlope gridRead
  exact HasDerivAt.fun_sum fun j _ => (mode_hasDerivAt j x).smul_const _

section Approximation

variable [CompleteSpace E]

/-- The precise univariate data used by the coefficient-decay argument;
for the local table this is supplied separately for each pure slice. -/
structure SliceCertificate (k : ℕ) (f : ℝ → E) (B : ℝ) where
  profiles : ℕ → ℝ → E
  value_eq : profiles 0 = f
  continuous : ∀ q ≤ k+4, ContinuousOn (profiles q) unit
  derive : ∀ q < k+4, ∀ x ∈ unit, HasDerivAt (profiles q) (profiles (q+1) x) x
  top_bound : ∀ x ∈ unit, ‖profiles (k+4) x‖ ≤ B

def baseError (M k : ℕ) (B : ℝ) : ℝ := 2*B / ((M-1 : ℕ) : ℝ)^(k+1)
def valueNorm (p : ℕ) : ℝ := 2*(p : ℝ)
def slopeNorm (p : ℕ) : ℝ := 4*(p : ℝ)^3

private theorem baseError_nonneg (M k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ baseError M k B := by unfold baseError; positivity
private theorem valueNorm_nonneg (p : ℕ) : 0 ≤ valueNorm p := by unfold valueNorm; positivity
private theorem slopeNorm_nonneg (p : ℕ) : 0 ≤ slopeNorm p := by unfold slopeNorm; positivity

omit [CompleteSpace E] in
private theorem fit_value_norm {p : ℕ} (hp : 0 < p) (f : ℝ → E) {H x : ℝ}
    (hH : 0 ≤ H) (hx : x ∈ unit) (hf : ∀ i ≤ p, ‖f (node p i)‖ ≤ H) :
    ‖interpolate p f x‖ ≤ valueNorm p * H :=
  interpolate_norm hp f hH hx hf

omit [CompleteSpace E] in
private theorem fit_slope_norm {p : ℕ} (hp : 0 < p) (f : ℝ → E) {H x : ℝ}
    (hH : 0 ≤ H) (hx : x ∈ unit) (hf : ∀ i ≤ p, ‖f (node p i)‖ ≤ H) :
    ‖interpolateSlope p f x‖ ≤ slopeNorm p * H :=
  interpolateSlope_norm hp f hH hx hf

/-- Transfer the verified Chebyshev truncation estimates to the actual
cosine-grid interpolant, for both value and derivative. -/
theorem interpolate_rates {p M k : ℕ} (hp : 0 < p) (hM : M ≤ p+1)
    (hFreq : 2*(k+4) ≤ M) {f : ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (cert : SliceCertificate k f B) {x : ℝ} (hx : x ∈ unit) :
    ‖f x - interpolate p f x‖ ≤ (1+valueNorm p) * baseError M k B ∧
      ‖cert.profiles 1 x - interpolateSlope p f x‖ ≤ (2+slopeNorm p) * baseError M k B := by
  let a := modeCoefficient f
  let R := baseError M k B
  let P : ℝ → E := fun y => ∑ j ∈ Finset.range M, mode j y • a j
  let DP : ℝ → E := fun y => ∑ j ∈ Finset.range M, modeSlope j y • a j
  have hR : 0 ≤ R := baseError_nonneg _ _ hB
  have hBounds (y : ℝ) (hy : y ∈ unit) :
      ‖f y - P y‖ ≤ R ∧ ‖cert.profiles 1 y - DP y‖ ≤ 2*R := by
    have ht := truncation_bounds_from_derivatives (by omega : 2 ≤ M) hFreq _
      cert.continuous cert.derive hB cert.top_bound hy
    rw [cert.value_eq] at ht
    constructor
    · exact ht.1
    · have he : (2*(2*B))/((M-1 : ℕ) : ℝ)^(k+1) = 2*R := by
        rw [show R = baseError M k B from rfl, baseError, mul_div_assoc]
      exact ht.2.trans_eq he
  have he (read : ℕ → ℝ) :
      gridRead p read (fun y => f y - P y) =
        gridRead p read f - ∑ j ∈ Finset.range M, read j • a j := by
    rw [gridRead_sub, gridRead_partialModes hp hM read a]
  have heV : interpolate p (fun y => f y - P y) x = interpolate p f x - P x :=
    he (fun j => mode j x)
  have heD : interpolateSlope p (fun y => f y - P y) x = interpolateSlope p f x - DP x :=
    he (fun j => modeSlope j x)
  have hV := fit_value_norm hp (fun y => f y-P y) hR hx (fun i _ => (hBounds _ (node_unit p i)).1)
  have hD := fit_slope_norm hp (fun y => f y-P y) hR hx (fun i _ => (hBounds _ (node_unit p i)).1)
  rw [heV] at hV
  rw [heD] at hD
  constructor
  · calc
      _ = ‖(f x - P x) - (interpolate p f x - P x)‖ := by congr 1; abel
      _ ≤ R + valueNorm p * R := (norm_sub_le _ _).trans (add_le_add (hBounds x hx).1 hV)
      _ = _ := by change R + valueNorm p * R = (1+valueNorm p)*R; ring
  · calc
      _ = ‖(cert.profiles 1 x - DP x) - (interpolateSlope p f x - DP x)‖ := by congr 1; abel
      _ ≤ 2*R + slopeNorm p * R := (norm_sub_le _ _).trans (add_le_add (hBounds x hx).2 hD)
      _ = _ := by change 2*R + slopeNorm p * R = (2+slopeNorm p)*R; ring

section Cube

/-- Local orders are N₀,M₀,M₀. The definitions allow the three
orders to differ to make coordinate permutations explicit. -/
def interpolateUV (pu pv : ℕ) (F : ℝ → ℝ → ℝ → E) (u v z : ℝ) : E :=
  interpolate pu (fun x => interpolate pv (fun y => F x y z) v) u

def interpolateCube (pu pv pz : ℕ) (F : ℝ → ℝ → ℝ → E) (u v z : ℝ) : E :=
  interpolate pz (fun s => interpolateUV pu pv F u v s) z

def interpolateCubeSlopeZ (pu pv pz : ℕ) (F : ℝ → ℝ → ℝ → E) (u v z : ℝ) : E :=
  interpolateSlope pz (fun s => interpolateUV pu pv F u v s) z

omit [CompleteSpace E] in
theorem interpolateCube_at_node {pu pv pz i j l : ℕ}
    (hu : 0 < pu) (hv : 0 < pv) (hz : 0 < pz)
    (hi : i ≤ pu) (hj : j ≤ pv) (hl : l ≤ pz) (F : ℝ → ℝ → ℝ → E) :
    interpolateCube pu pv pz F (node pu i) (node pv j) (node pz l) =
      F (node pu i) (node pv j) (node pz l) := by
  rw [interpolateCube, interpolate_at_node hz hl, interpolateUV,
    interpolate_at_node hu hi, interpolate_at_node hv hj]

omit [CompleteSpace E] in
theorem interpolateCube_hasDerivZ (pu pv pz : ℕ) (F : ℝ → ℝ → ℝ → E)
    (u v z : ℝ) :
    HasDerivAt (interpolateCube pu pv pz F u v) (interpolateCubeSlopeZ pu pv pz F u v z) z :=
  interpolate_hasDerivAt pz (fun s => interpolateUV pu pv F u v s) z

omit [CompleteSpace E] in
theorem interpolateCube_rotate (pu pv pz : ℕ) (F : ℝ → ℝ → ℝ → E)
    (u v z : ℝ) :
    interpolateCube pu pv pz F u v z =
      interpolateCube pv pz pu (fun y s x => F x y s) v z u := by
  unfold interpolateCube interpolateUV interpolate
  rw [gridRead_comm pz pu]
  congr 1
  funext x
  exact gridRead_comm pz pv _ _ (fun s y => F x y s)

def uvError (pu pv M k : ℕ) (B : ℝ) : ℝ :=
  (1+valueNorm pu)*baseError M k B + valueNorm pu*((1+valueNorm pv)*baseError M k B)

def cubeValueError (pu pv pz M k : ℕ) (B : ℝ) : ℝ :=
  (1+valueNorm pz)*baseError M k B + valueNorm pz*uvError pu pv M k B

def cubeSlopeError (pu pv pz M k : ℕ) (B : ℝ) : ℝ :=
  (2+slopeNorm pz)*baseError M k B + slopeNorm pz*uvError pu pv M k B

private theorem uv_error_nonneg (pu pv M k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ uvError pu pv M k B := by
  unfold uvError
  have hp := valueNorm_nonneg pu
  have hq := valueNorm_nonneg pv
  have hR := baseError_nonneg M k hB
  positivity

private theorem interpolateUV_rate {pu pv M k : ℕ}
    (hpu : 0 < pu) (hpv : 0 < pv) (hmu : M ≤ pu+1) (hmv : M ≤ pv+1)
    (hFreq : 2*(k+4) ≤ M) (F : ℝ → ℝ → ℝ → E) {B : ℝ} (hB : 0 ≤ B)
    (certU : ∀ v ∈ unit, ∀ z ∈ unit, SliceCertificate k (fun x => F x v z) B)
    (certV : ∀ u ∈ unit, ∀ z ∈ unit, SliceCertificate k (fun y => F u y z) B)
    {u v z : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) (hz : z ∈ unit) :
    ‖F u v z - interpolateUV pu pv F u v z‖ ≤ uvError pu pv M k B := by
  let G : ℝ → E := fun x => F x v z
  let H : ℝ → E := fun x => interpolate pv (fun y => F x y z) v
  have hG := (interpolate_rates hpu hmu hFreq hB (certU v hv z hz) hu).1
  have hN := fit_value_norm hpu (fun x => G x-H x)
    (show 0 ≤ (1+valueNorm pv)*baseError M k B from
      mul_nonneg (by linarith [valueNorm_nonneg pv]) (baseError_nonneg _ _ hB))
    hu (fun i _ => (interpolate_rates hpv hmv hFreq hB (certV _ (node_unit pu i) z hz) hv).1)
  change ‖gridRead pu (fun j => mode j u) (fun x => G x-H x)‖ ≤ _ at hN
  rw [gridRead_sub] at hN
  change ‖interpolate pu G u - interpolate pu H u‖ ≤ _ at hN
  change ‖G u - interpolate pu H u‖ ≤ _
  rw [show G u - interpolate pu H u =
    (G u - interpolate pu G u) + (interpolate pu G u - interpolate pu H u) by abel]
  exact (norm_add_le _ _).trans (add_le_add hG hN)

/-- Appendix A transfer to the actual sampled cosine cube: only the
pure derivatives along u, v, and z are required. The two terms in
each error bound are exactly the decomposition into the z error and
the z readout applied to the other-axis error. -/
theorem interpolateCube_rates {pu pv pz M k : ℕ}
    (hpu : 0 < pu) (hpv : 0 < pv) (hpz : 0 < pz)
    (hmu : M ≤ pu+1) (hmv : M ≤ pv+1) (hmz : M ≤ pz+1)
    (hFreq : 2*(k+4) ≤ M) (F : ℝ → ℝ → ℝ → E) {B : ℝ} (hB : 0 ≤ B)
    (certU : ∀ v ∈ unit, ∀ z ∈ unit, SliceCertificate k (fun x => F x v z) B)
    (certV : ∀ u ∈ unit, ∀ z ∈ unit, SliceCertificate k (fun y => F u y z) B)
    (certZ : ∀ u ∈ unit, ∀ v ∈ unit, SliceCertificate k (fun s => F u v s) B)
    {u v z : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) (hz : z ∈ unit) :
    ‖F u v z - interpolateCube pu pv pz F u v z‖ ≤ cubeValueError pu pv pz M k B ∧
    ‖(certZ u hu v hv).profiles 1 z - interpolateCubeSlopeZ pu pv pz F u v z‖ ≤
      cubeSlopeError pu pv pz M k B := by
  let G := fun s => F u v s
  let H := fun s => interpolateUV pu pv F u v s
  have hD (i : ℕ) (_ : i ≤ pz) :
      ‖G (node pz i) - H (node pz i)‖ ≤ uvError pu pv M k B :=
    interpolateUV_rate hpu hpv hmu hmv hFreq F hB certU certV hu hv (node_unit pz i)
  have hN := fit_value_norm hpz (fun s => G s-H s) (uv_error_nonneg pu pv M k hB) hz hD
  have hS := fit_slope_norm hpz (fun s => G s-H s) (uv_error_nonneg pu pv M k hB) hz hD
  change ‖gridRead pz (fun j => mode j z) (fun s => G s-H s)‖ ≤ _ at hN
  change ‖gridRead pz (fun j => modeSlope j z) (fun s => G s-H s)‖ ≤ _ at hS
  rw [gridRead_sub] at hN hS
  change ‖interpolate pz G z - interpolate pz H z‖ ≤ _ at hN
  change ‖interpolateSlope pz G z - interpolateSlope pz H z‖ ≤ _ at hS
  obtain ⟨hg, hg'⟩ := interpolate_rates hpz hmz hFreq hB (certZ u hu v hv) hz
  constructor
  · change ‖G z - interpolate pz H z‖ ≤ _
    rw [show G z - interpolate pz H z =
      (G z - interpolate pz G z) + (interpolate pz G z - interpolate pz H z) by abel]
    exact (norm_add_le _ _).trans (add_le_add hg hN)
  · let D := (certZ u hu v hv).profiles 1 z
    change ‖D - interpolateSlope pz H z‖ ≤ _
    rw [show D - interpolateSlope pz H z =
      (D - interpolateSlope pz G z) + (interpolateSlope pz G z - interpolateSlope pz H z) by abel]
    exact (norm_add_le _ _).trans (add_le_add hg' hS)

/-- The value transfer loss grows at most linearly in the number
of product modes. The manuscript chooses (M₀²,M₀,M₀). -/
theorem cubeValueError_bound {pu pv pz M k : ℕ} (hpu : 0 < pu) (hpv : 0 < pv) (hpz : 0 < pz)
    {B : ℝ} (hB : 0 ≤ B) :
    cubeValueError pu pv pz M k B ≤
      21 * (pu : ℝ) * (pv : ℝ) * (pz : ℝ) * baseError M k B := by
  let x := (pu : ℝ)
  let y := (pv : ℝ)
  let z := (pz : ℝ)
  let R := baseError M k B
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.succ_le_of_lt hpu)
  have hy : 1 ≤ y := by
    dsimp [y]
    exact_mod_cast (Nat.succ_le_of_lt hpv)
  have hz : 1 ≤ z := by
    dsimp [z]
    exact_mod_cast (Nat.succ_le_of_lt hpz)
  have hR := baseError_nonneg M k hB
  have hxy : 1 ≤ x*y := by exact one_le_mul_of_one_le_of_one_le hx hy
  have hxyx : x ≤ x*y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ x)
  have h1 : (1+2*x) + (2*x)*(1+2*y) ≤ 9*x*y := by
    have hs := mul_le_mul_of_nonneg_left (by linarith : 1+2*y ≤ 3*y) (by linarith : 0 ≤ 2*x)
    linarith
  have h2 : 1+2*z + (2*z)*((1+2*x)+(2*x)*(1+2*y)) ≤ 21*x*y*z := by
    have hs := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2*z)
    have ht := mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ 3*z)
    nlinarith only [hs, ht, hz]
  have h := mul_le_mul_of_nonneg_right h2 hR
  change ((1+2*z)*R + (2*z)*((1+2*x)*R+(2*x)*((1+2*y)*R))) ≤ 21*x*y*z*R
  convert h using 1
  ring

/-- A slope readout loses at most two additional powers of the order
of the differentiated axis; together the manuscript's value and
slope readouts lose at most order M₀⁸, even along the finest axis. -/
theorem cubeSlopeError_bound {pu pv pz M k : ℕ} (hpu : 0 < pu) (hpv : 0 < pv) (hpz : 0 < pz)
    {B : ℝ} (hB : 0 ≤ B) :
    cubeSlopeError pu pv pz M k B ≤
      42 * (pu : ℝ) * (pv : ℝ) * (pz : ℝ)^3 * baseError M k B := by
  let x := (pu : ℝ)
  let y := (pv : ℝ)
  let z := (pz : ℝ)
  let R := baseError M k B
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.succ_le_of_lt hpu)
  have hy : 1 ≤ y := by
    dsimp [y]
    exact_mod_cast (Nat.succ_le_of_lt hpv)
  have hz : 1 ≤ z := by
    dsimp [z]
    exact_mod_cast (Nat.succ_le_of_lt hpz)
  have hR := baseError_nonneg M k hB
  have hz3 : 1 ≤ z^3 := one_le_pow₀ hz
  have hxy : 1 ≤ x*y := by exact one_le_mul_of_one_le_of_one_le hx hy
  have hxyx : x ≤ x*y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ x)
  have h1 : (1+2*x) + (2*x)*(1+2*y) ≤ 9*x*y := by
    have hs := mul_le_mul_of_nonneg_left (by linarith : 1+2*y ≤ 3*y) (by linarith : 0 ≤ 2*x)
    linarith
  have h2 : 2+4*z^3 + (4*z^3)*((1+2*x)+(2*x)*(1+2*y)) ≤ 42*x*y*z^3 := by
    have hz0 : 0 ≤ z := by linarith
    have hs := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*z^3)
    have ht := mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ 6*z^3)
    nlinarith only [hs, ht, hz3]
  have h := mul_le_mul_of_nonneg_right h2 hR
  change ((2+4*z^3)*R + (4*z^3)*((1+2*x)*R+(2*x)*((1+2*y)*R))) ≤ 42*x*y*z^3*R
  convert h using 1
  ring

end Cube

end Approximation

end

end ColdStartV13.QuadratureTensor

