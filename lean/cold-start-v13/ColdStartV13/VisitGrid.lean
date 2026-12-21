import ColdStartV13.InitialRow

/-!
# Graded local clocks and column speeds, §§4–5

The two smaller orders are M = 2^p, so the root used by the clock is
computed recursively using p square roots. The output slice is an actual
copy of a grid row: endpoint gain and central angle, not a new evaluation.
-/

namespace ColdStartV13.VisitGrid

open Real Quadrature QuadratureError VisitScales VisitShift

noncomputable section

def root : ℕ → ℝ → ℝ
  | 0, x => x
  | p+1, x => √(root p x)

variable {p : ℕ} {R₀ L u v z x q r δ : ℝ}

theorem root_nn (p : ℕ) (hx : 0 ≤ x) : 0 ≤ root p x := by
  cases p with
  | zero => exact hx
  | succ => exact sqrt_nonneg _

theorem root_pow (p : ℕ) (hx : 0 ≤ x) : (root p x) ^ (2^p) = x := by
  induction p with
  | zero => simp [root]
  | succ p ih =>
    rw [root, pow_succ 2, Nat.mul_comm (2^p), pow_mul, sq_sqrt (root_nn p hx), ih]

theorem root_le_one (p : ℕ) (hx : x ≤ 1) : root p x ≤ 1 := by
  induction p with
  | zero => exact hx
  | succ p ih => exact sqrt_le_one.mpr ih

def alpha (p : ℕ) (R₀ : ℝ) := 1 - root p (1-endpoint R₀)

def time (p : ℕ) (R₀ v : ℝ) := 1 - (1 - alpha p R₀ * v)^(2^p)

def tilt (R₀ L z : ℝ) := (R₀^2 / L) * (1/2-z)

theorem endpoint_le_one (R₀ : ℝ) : endpoint R₀ ≤ 1 :=
  sqrt_le_one.mpr (by nlinarith)

theorem alpha_bounds (p : ℕ) (R₀ : ℝ) : 0 ≤ alpha p R₀ ∧ alpha p R₀ ≤ 1 := by
  have he : 0 ≤ endpoint R₀ := sqrt_nonneg _
  exact ⟨sub_nonneg.mpr (root_le_one p (by linarith)),
    sub_le_self _ (root_nn p (sub_nonneg.mpr (endpoint_le_one _)))⟩

theorem time_zero (p : ℕ) (R₀ : ℝ) : time p R₀ 0 = 0 := by simp [time]

theorem time_one (p : ℕ) (R₀ : ℝ) : time p R₀ 1 = endpoint R₀ := by
  rw [time, alpha, mul_one, sub_sub_cancel, root_pow p (sub_nonneg.mpr (endpoint_le_one _)),
    sub_sub_cancel]

theorem time_bounds (p : ℕ) (R₀ : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1) :
    0 ≤ time p R₀ v ∧ time p R₀ v ≤ endpoint R₀ := by
  obtain ⟨ha, ha1⟩ := alpha_bounds p R₀
  have hav := mul_le_of_le_one_right ha hv
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith : 0 ≤ 1-alpha p R₀ * v)
    (sub_le_self _ (mul_nonneg ha hv0))), ?_⟩
  conv => rhs; rw [← time_one p R₀]
  unfold time
  apply sub_le_sub_left
  apply pow_le_pow_left₀ _ (by linarith)
  linarith

theorem tilt_abs (hL : 0 < L) (hz0 : 0 ≤ z) (hz : z ≤ 1) :
    |tilt R₀ L z| ≤ R₀^2/L := by
  rw [tilt, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R₀^2/L)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Triples (clock time, gain grid, angular grid). The first factor does
not enter the radius, but is retained to keep all column labels distinct. -/
abbrev Clock (p : ℕ) := Fin ((2^p)^2 + 1)
abbrev Axis (p : ℕ) := Fin (2^p + 1)
abbrev Cube (p : ℕ) := Clock p × Axis p × Axis p

def tAt (p : ℕ) (R₀ : ℝ) (j : Cube p) :=
  time p R₀ (node (2^p) j.2.1)

def θAt (p : ℕ) (R₀ L : ℝ) (j : Cube p) :=
  tilt R₀ L (node (2^p) j.2.2)

def scale (p : ℕ) (R₀ L : ℝ) (j : Cube p) :=
  radial (tAt p R₀ j) (θAt p R₀ L j)

theorem geometry (hp : 0 < R₀) (hu : R₀ ≤ 1/2) (hl : 2 ≤ L) (j : Cube p) :
    Geometry R₀ L (tAt p R₀ j) (θAt p R₀ L j) := by
  have hv := node_mem_unitInterval (2^p) j.2.1
  have hz := node_mem_unitInterval (2^p) j.2.2
  have ht := time_bounds p R₀ hv.1 hv.2
  exact ⟨hp, hu, hl, ht.1, ht.2, tilt_abs (by linarith) hz.1 hz.2⟩

theorem scale_bounds (hp : 0 < R₀) (hu : R₀ ≤ 1/2) (hl : 2 ≤ L) (j : Cube p) :
    0 < scale p R₀ L j ∧ scale p R₀ L j ≤ 1 := by
  have hb := (geometry hp hu hl j).radial_bounds.2.2
  exact ⟨lt_of_lt_of_le (by positivity) hb.1, hb.2⟩

def outIndex (i : Clock p) : Cube p :=
  (i, Fin.last _, ⟨2^p/2, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩)

theorem last_node (p : ℕ) : node (2^p) (2^p) = 1 := by
  have hp : ((2^p : ℕ) : ℝ) ≠ 0 := by positivity
  rw [node, angle, mul_comm _ π, mul_div_cancel_right₀ _ hp, cos_pi]
  norm_num

theorem mid_node (hp : 1 ≤ p) : node (2^p) (2^p/2) = 1/2 := by
  have hf : 2 * (2^p/2) = 2^p := Nat.mul_div_cancel' (pow_dvd_pow 2 hp)
  have hc : 2 * ((2^p/2 : ℕ) : ℝ) = ((2^p:ℕ):ℝ) := by exact_mod_cast hf
  have hd : ((2^p:ℕ):ℝ) ≠ 0 := by positivity
  have he : angle (2^p) (2^p/2) = π/2 := by
    rw [angle, div_eq_div_iff hd (by norm_num)]
    rw [← hc]
    ring
  rw [node, he, cos_pi_div_two, sub_zero]

theorem out_coords (hp : 1 ≤ p) (i : Clock p) (R₀ L : ℝ) :
    tAt p R₀ (outIndex i) = endpoint R₀ ∧ θAt p R₀ L (outIndex i) = 0 := by
  constructor
  · change time p R₀ (node (2^p) (2^p)) = _
    rw [last_node, time_one]
  · change tilt R₀ L (node (2^p) (2^p/2)) = _
    rw [mid_node hp, tilt, sub_self, mul_zero]

theorem out_copy (hp : 1 ≤ p) (i : Clock p) (hR : 0 < R₀) (hu : R₀ ≤ 1/2)
    (L : ℝ) :
    scale p R₀ L (outIndex i) = R₀ ∧ retained R₀ (tAt p R₀ (outIndex i)) = 0 := by
  obtain ⟨ht, hθ⟩ := out_coords hp i R₀ L
  have h : 0 < 1 - R₀^2 := by nlinarith
  constructor
  · rw [scale, ht, hθ, radial, endpoint, sq_sqrt h.le, sub_sub_cancel,
      zero_pow (by decide : 2 ≠ 0), sub_zero, sqrt_sq hR.le]
  · rw [retained, ht, endpoint, div_self (sqrt_pos_of_pos h).ne', sub_self]

end

end ColdStartV13.VisitGrid
