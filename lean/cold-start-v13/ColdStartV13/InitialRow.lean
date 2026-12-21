import ColdStartV13.VisitShift
import ColdStartV13.QuadratureFitTransfer

/-!
# Initial affine correction and D bound for §5

The initial center correction is −tᵢ times an integral of a least-squares
fit. Its row is obtained by applying the fitted primitive to the standard
basis. The two padded endpoints have zero coefficient, so the row matches
the interior rule. The integral here defines the *mathematical* coefficient;
a counted arithmetic implementation must still integrate polynomials.
-/

namespace ColdStartV13.InitialRow

open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureFitTransfer ColdStartV13.VisitShift
open Finset Real MeasureTheory

noncomputable section

variable {n M : ℕ} {v L C : ℝ}

/-- tᵢ=v/2. The factor −v/4 is −tᵢ times the change of interval. -/
def coeff (n M : ℕ) (v : ℝ) (i : Grid n) : ℝ :=
  -(v/4) * ∫ x in (0:ℝ)..v, (weightedFit n M (Pi.single i 1)).eval x

theorem coeff_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Grid n → E) (M : ℕ) (v : ℝ) :
    ∑ i, coeff n M v i • h i =
      -(v/4) • ∫ x in (0:ℝ)..v, fitFunction n M h x := by
  let f : Grid n → ℝ → ℝ := fun i x => (weightedFit n M (Pi.single i 1)).eval x
  have hf (i : Grid n) : Continuous (f i) := Polynomial.continuous _
  change _ = -(v/4) • ∫ x in (0:ℝ)..v, ∑ i, f i x • h i
  rw [intervalIntegral.integral_finsetSum (f := fun i x => f i x • h i)
    (fun i _ => ((hf i).smul continuous_const).intervalIntegrable _ _), Finset.smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [intervalIntegral.integral_smul_const, ← mul_smul]; rfl

/-- The center formula on the original interval [0,c], c=1/2. -/
theorem center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (X Z : E) (h : Grid n → E) (M : ℕ) (v : ℝ) :
    X + (v/2) • (Z - ∫ x in (0:ℝ)..v/2, fitFunction n M h (x / (1/2))) =
      X + (v/2) • Z + ∑ i, coeff n M v i • h i := by
  rw [coeff_action, intervalIntegral.integral_comp_div (fitFunction n M h) (by norm_num),
    zero_div, show v/2/(1/2) = v by ring, smul_sub, ← mul_smul,
    show v/2*(1/2) = v/4 by ring, neg_smul]
  abel

theorem scalar_action (hM : 2 ≤ M) (ho : order n = M^2) (h : Grid n → ℝ) (v : ℝ) :
    ∑ i, coeff n M v i * h i =
      -(v/4) * ∫ x in (0:ℝ)..v, (weightedFit n M h).eval x := by
  have he : fitFunction n M h = fun x => (weightedFit n M h).eval x := by
    funext x
    exact map_fitFunction hM ho (ContinuousLinearMap.id ℝ ℝ) h x
  simpa only [he, smul_eq_mul] using coeff_action h M v

theorem coeff_endpoint (hM : 2 ≤ M) (ho : order n = M^2)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (i : Grid n) (hi : i.val = 0 ∨ i.val = order n) :
    coeff n M v i = 0 := by
  have hw : fejer n i = 0 := by
    rcases hi with h | h <;> rw [h]
    · exact (fejer_endpoint_zero n).1
    · exact (fejer_endpoint_zero n).2
  have hE : sampleEnergy n (Pi.single i 1) = 0 := by
    simp [sampleEnergy, Pi.single_apply, hw]
  have he := weightedFit_primitive_stability (Pi.single i 1) hM ho hv hv1
  rw [hE, sqrt_zero, abs_nonpos_iff] at he
  rw [coeff, he, mul_zero]

theorem sample_le (ho : order n = M^2) (w : Grid n → ℝ) :
    √(sampleEnergy n w) ≤ 2/(M:ℝ) * normRow w := by
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by positivity) (normRow_nn _), ?_⟩
  rw [mul_pow, normRow_sq, Finset.mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hf := (fejer_bounds n i).2
  conv at hf => rhs; rw [ho, Nat.cast_pow]
  apply hf.trans
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Duality test at the coefficient row itself. -/
theorem coeff_bound (hM : 2 ≤ M) (ho : order n = M^2) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    normRow (coeff n M v) ≤ 1 / (2 * (M:ℝ)) := by
  let w := coeff n M v
  have hact : normRow w ^ 2 =
      -(v/4) * ∫ x in (0:ℝ)..v, (weightedFit n M w).eval x := by
    rw [normRow_sq, ← scalar_action hM ho w v]
    exact sum_congr rfl fun i _ => pow_two (w i)
  have hi := (weightedFit_primitive_stability w hM ho hv hv1).trans (sample_le ho w)
  have hb : normRow w ^ 2 ≤ 1/(2*(M:ℝ))*normRow w := by
    calc
      _ = |-(v/4) * ∫ x in (0:ℝ)..v, (weightedFit n M w).eval x| := by
        rw [← hact, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1/4 * (2/(M:ℝ) * normRow w) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ v/4)]
        exact mul_le_mul (by linarith) hi (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rcases (normRow_nn w).eq_or_lt with h | h
  · change normRow w ≤ _
    rw [← h]
    positivity
  · rw [pow_two] at hb
    exact (mul_le_mul_iff_left₀ h).mp hb

theorem initial_ready (q : ℝ) (hM : 2 ≤ M) (ho : order n = M^2)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hl : 0 < L) (hLM : L ≤ M) (hc : 2 ≤ C) :
    Ready q L C 0 (√(1-(v/2)^2)) (1/2) (coeff n M v) (fun _ => 1/2) := by
  have hr : 1/2 ≤ √(1-(v/2)^2) := le_sqrt_of_sq_le (by nlinarith)
  apply Ready.initial _ _ hr (sqrt_le_one.mpr (by nlinarith)) hl (by linarith)
  apply (coeff_bound hM ho hv hv1).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

open ColdStartV13.Precision

variable {K A s : ℕ}

def gridIndex (A K : ℕ) := M₀ A K ^ 2 / 2 - 1

theorem grid_order (hk : 16 ≤ K) (h : K = 2^s) (ha : 3 ≤ A) :
    order (gridIndex A K) = M₀ A K ^ 2 := by
  have h2 : 2 ∣ M₀ A K ^ 2 := by
    rw [M₀_dyadic h, ← pow_mul]
    have hs := exponent_ge_four hk h
    have he : 1 ≤ s*A*2 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by decide)
    exact pow_dvd_pow 2 he
  have hm : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
  have hh : 2 ≤ M₀ A K ^ 2 := (show 2 ≤ M₀ A K by omega).trans
    (Nat.le_self_pow (by decide) _)
  rw [order, gridIndex, Nat.sub_add_cancel (by omega : 1 ≤ M₀ A K ^ 2 / 2),
    Nat.mul_div_cancel' h2]

/-- Genuine initial rows for all cosine-grid times, including the
padded endpoints. The same d-independent constant C≥2 can be used by
the later local estimates. -/
theorem scheduled_ready (hk : 16 ≤ K) (h : K = 2^s) (ha : 3 ≤ A) (hA : A^2 ≤ K)
    (hc : 2 ≤ C) (i : Grid (gridIndex A K)) :
    let v := node (order (gridIndex A K)) i
    Ready (q A K) (bits A K s) C 0 (√(1-(v/2)^2)) (1/2)
      (coeff (gridIndex A K) (M₀ A K) v) (fun _ => 1/2) := by
  intro v
  have hs := exponent_ge_four hk h
  have hm : K ≤ M₀ A K := Nat.le_self_pow (by omega) _
  have hl : 0 < bits A K s := Nat.mul_pos (by positivity) (Nat.mul_pos (by omega) (by omega))
  have hLM : bits A K s ≤ M₀ A K :=
    (bits_le hk h hA).trans (Nat.pow_le_pow_right (by omega) ha)
  have hv := node_mem_unitInterval (order (gridIndex A K)) i
  exact initial_ready _ (by omega) (grid_order hk h ha) hv.1 hv.2 (by exact_mod_cast hl)
    (by exact_mod_cast hLM) hc

end

end ColdStartV13.InitialRow
