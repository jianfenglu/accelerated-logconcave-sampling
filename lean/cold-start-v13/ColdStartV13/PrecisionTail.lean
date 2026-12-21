import ColdStartV13.Precision
import ColdStartV13.QuadratureTensor

/-!
# Absorbing the tensor quadrature constants into the precision schedule

The input bound in §4 includes the cost of differentiating an interpolant
and of taking every one of the three one-dimensional interpolation errors.
This file proves only the numerical decay after the derivative estimate;
it does not supply that analytic estimate.
-/

namespace ColdStartV13.Precision

variable {A K s C b d L : ℕ}

private theorem base_lower (hk : (2:ℝ) ≤ K) (ha : 1 ≤ A) :
    (K : ℝ) ^ (A-1) ≤ (M₀ A K : ℝ) - 1 := by
  have hu : 1 ≤ (K : ℝ) ^ (A-1) := one_le_pow₀ (by linarith)
  rw [M₀, Nat.cast_pow]
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ (K : ℝ)^(A-1) * 2 := by linarith
    _ ≤ (K : ℝ)^(A-1) * K := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = (K : ℝ)^A := by rw [← pow_succ, Nat.sub_add_cancel ha]

private theorem exponent_trade (hL : 6 ≤ L) (ha : 1 + 2*(3+3*C+b) ≤ A) :
    L + L + L + 3*(C*L) + b*L ≤ (A-1)*(L-3) := by
  calc
    _ = (3+3*C+b)*L := by ring
    _ ≤ (3+3*C+b)*(2*(L-3)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*(3+3*C+b))*(L-3) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem bits_lower (hk : 16 ≤ K) (h : K = 2^s) (ha : 1 ≤ A) :
    K^2 ≤ bits A K s ∧ 8*A ≤ bits A K s := by
  have hs := exponent_ge_four hk h
  have hsA : 1 ≤ s*A := Nat.mul_pos (by omega) ha
  have hk2 : 8 ≤ K^2 := by nlinarith
  refine ⟨Nat.le_mul_of_pos_right _ hsA, ?_⟩
  exact Nat.mul_le_mul hk2 (Nat.le_mul_of_pos_left _ (by omega))

/-- A power of K absorbs the absolute factor 84, another absorbs M₀⁸,
and a third absorbs √d. No asymptotic convention or unspecified threshold
is needed for the remaining exponent comparison. -/
theorem tensor_decay (hk : 84 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K)
    (ha : 1 + 2*(3+3*C+b) ≤ A) (hd : (d : ℝ) ≤ W K) :
    (84 : ℝ) * (M₀ A K : ℝ)^8 * √(d:ℝ) * (bits A K s : ℝ)^(C*bits A K s) /
      ((M₀ A K : ℝ)-1)^(bits A K s - 3) ≤ ε₀ A K ^ b := by
  let L := bits A K s
  have hk16 : 16 ≤ K := by omega
  have ha1 : 1 ≤ A := by omega
  have hk84 : (84:ℝ) ≤ K := by exact_mod_cast hk
  have hk2 : (2:ℝ) ≤ K := by linarith
  have hk1 : (1:ℝ) ≤ K := by linarith
  have hk0 : (0:ℝ) < K := by linarith
  have hL : K^2 ≤ L ∧ 8*A ≤ L := bits_lower hk16 h ha1
  have hL6 : 6 ≤ L := by nlinarith [hL.1]
  have hbase := base_lower hk2 ha1
  have hp : 0 < (M₀ A K : ℝ)-1 := lt_of_lt_of_le (by positivity) hbase
  have hc : (84:ℝ) ≤ (K:ℝ)^L :=
    hk84.trans (by simpa using pow_le_pow_right₀ hk1 (show 1 ≤ L by omega))
  have hm : (M₀ A K : ℝ)^8 ≤ (K:ℝ)^L := by
    rw [M₀, Nat.cast_pow, ← pow_mul, Nat.mul_comm A 8]
    exact pow_le_pow_right₀ hk1 hL.2
  have hsq : √(d:ℝ) ≤ (K:ℝ)^L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hd.trans ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk1 (show K^2 ≤ L*2 by omega)
  have hg : (L:ℝ)^(C*L) ≤ (K:ℝ)^(3*(C*L)) := by
    rw [pow_mul (K:ℝ) 3 (C*L)]
    have hL3 : (L:ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast bits_le hk16 h hA
    exact pow_le_pow_left₀ (by positivity) hL3 _
  have ht : ((2:ℝ)^L)^b ≤ (K:ℝ)^(b*L) := by
    rw [← pow_mul, Nat.mul_comm L b]
    exact pow_le_pow_left₀ (by norm_num) hk2 _
  rw [ε₀_dyadic hk16 h, inv_pow, inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc
    _ ≤ (K:ℝ)^L * (K:ℝ)^L * (K:ℝ)^L * (K:ℝ)^(3*(C*L)) * (K:ℝ)^(b*L) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hc hm (by positivity)
        (by positivity)) hsq (by positivity) (by positivity))
        hg (by positivity) (by positivity)) ht (by positivity) (by positivity)
    _ = (K:ℝ)^(L + L + L + 3*(C*L) + b*L) := by simp only [pow_add]
    _ ≤ (K:ℝ)^((A-1)*(L-3)) := pow_le_pow_right₀ hk1 (exponent_trade hL6 ha)
    _ = ((K:ℝ)^(A-1))^(L-3) := pow_mul _ _ _
    _ ≤ ((M₀ A K : ℝ)-1)^(L-3) := pow_le_pow_left₀ (by positivity) hbase _

open ColdStartV13.QuadratureTensor

/-- Available polynomial order, even on the two smaller axes. -/
theorem bits_freq (hk : 16 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K) (ha : 4 ≤ A) :
    2 * ((bits A K s - 4) + 4) ≤ M₀ A K := by
  have hl := (bits_lower hk h (show 1 ≤ A by omega)).1
  have hl4 : 4 ≤ bits A K s := le_trans (by nlinarith) hl
  rw [Nat.sub_add_cancel hl4]
  calc
    _ ≤ K * K^3 := Nat.mul_le_mul (by omega) (bits_le hk h hA)
    _ = K^4 := by ring
    _ ≤ K^A := Nat.pow_le_pow_right (by omega) ha

/-- Works for any permutation of the manuscript's (M₀²,M₀,M₀) orders.
All powers b are permitted by selecting A large relative to b and C. -/
theorem scheduled_cube_errors {pu pv pz : ℕ} {D : ℝ}
    (hk : 84 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K)
    (ha : 1 + 2*(3+3*C+b) ≤ A) (hd : (d : ℝ) ≤ W K)
    (hpu : 0 < pu) (hpv : 0 < pv) (hpz : 0 < pz)
    (hvol : pu * pv * pz = M₀ A K ^ 4) (hz : pz ≤ M₀ A K ^ 2)
    (hD : 0 ≤ D) (hD' : D ≤ √(d:ℝ) * (bits A K s : ℝ)^(C*bits A K s)) :
    cubeValueError pu pv pz (M₀ A K) (bits A K s - 4) D ≤ ε₀ A K ^ b ∧
    cubeSlopeError pu pv pz (M₀ A K) (bits A K s - 4) D ≤ ε₀ A K ^ b := by
  let M := M₀ A K
  let L := bits A K s
  have hL : 4 ≤ L := by
    have hl : K^2 ≤ L := (bits_lower (by omega) h (show 1 ≤ A by omega)).1
    nlinarith
  have hM : 1 ≤ M := Nat.pow_pos (show 0 < K by omega)
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hv : (pu:ℝ) * pv * pz = (M:ℝ)^4 := by exact_mod_cast hvol
  have hR : 0 ≤ baseError M (L-4) D := by unfold baseError; positivity
  have he : (42:ℝ) * (M:ℝ)^8 * baseError M (L-4) D ≤ ε₀ A K ^ b := by
    apply le_trans _ (tensor_decay hk h hA ha hd)
    unfold baseError
    rw [Nat.cast_sub hM, Nat.cast_one, show L - 4 + 1 = L - 3 by omega]
    calc
      _ ≤ (42:ℝ) * (M:ℝ)^8 * (2 * (√(d:ℝ) * (L:ℝ)^(C*L)) / ((M:ℝ)-1)^(L-3)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD' (by norm_num))
            (pow_nonneg (by linarith) _)) (by positivity)
      _ = _ := by dsimp [M, L]; ring
  constructor
  · apply (cubeValueError_bound hpu hpv hpz hD).trans
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_right _ hR
    calc
      _ = 21 * ((pu:ℝ) * pv * pz) := by ring
      _ = 21 * (M:ℝ)^4 := by rw [hv]
      _ ≤ 42 * (M:ℝ)^8 :=
        mul_le_mul (by norm_num) (pow_le_pow_right₀ hm (by decide)) (by positivity) (by norm_num)
  · apply (cubeSlopeError_bound hpu hpv hpz hD).trans
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_right _ hR
    have hz' : (pz:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hz
    calc
      _ = 42 * ((pu:ℝ) * pv * pz) * (pz:ℝ)^2 := by ring
      _ = 42 * (M:ℝ)^4 * (pz:ℝ)^2 := by rw [hv]
      _ ≤ 42 * (M:ℝ)^4 * ((M:ℝ)^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz' _) (by positivity)
      _ = 42 * (M:ℝ)^8 := by ring

/-- Conditional only on one-dimensional slice certificates for the actual
function: all grid-order, frequency and numerical decay estimates are
supplied here for the manuscript's local grid, including its z derivative. -/
theorem scheduled_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ}
    (hk : 84 ≤ K) (h : K = 2^s) (hA : A^2 ≤ K)
    (ha : 1 + 2*(3+3*C+b) ≤ A) (hd : (d : ℝ) ≤ W K)
    (hD : 0 ≤ D) (hD' : D ≤ √(d:ℝ) * (bits A K s : ℝ)^(C*bits A K s))
    (F : ℝ → ℝ → ℝ → E)
    (certU : ∀ v ∈ unit, ∀ z ∈ unit, SliceCertificate (bits A K s-4) (fun x => F x v z) D)
    (certV : ∀ u ∈ unit, ∀ z ∈ unit, SliceCertificate (bits A K s-4) (fun y => F u y z) D)
    (certZ : ∀ u ∈ unit, ∀ v ∈ unit, SliceCertificate (bits A K s-4) (fun t => F u v t) D)
    {u v z : ℝ} (hu : u ∈ unit) (hv : v ∈ unit) (hz : z ∈ unit) :
    let M := M₀ A K
    ‖F u v z - interpolateCube (M^2) M M F u v z‖ ≤ ε₀ A K ^ b ∧
    ‖(certZ u hu v hv).profiles 1 z - interpolateCubeSlopeZ (M^2) M M F u v z‖ ≤
      ε₀ A K ^ b := by
  intro M
  have hM : 0 < M := Nat.pow_pos (show 0 < K by omega)
  have hM2 : 0 < M^2 := Nat.pow_pos hM
  have hM' : M ≤ M^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hvol : M^2 * M * M = M^4 := by ring
  obtain ⟨hvE, hsE⟩ := scheduled_cube_errors hk h hA ha hd hM2 hM hM hvol hM' hD hD'
  obtain ⟨hvF, hsF⟩ := interpolateCube_rates hM2 hM hM
    (show M ≤ M^2+1 by omega) (Nat.le_succ M) (Nat.le_succ M)
    (bits_freq (by omega) h hA (by omega)) F hD certU certV certZ hu hv hz
  exact ⟨hvF.trans hvE, hsF.trans hsE⟩

end ColdStartV13.Precision
