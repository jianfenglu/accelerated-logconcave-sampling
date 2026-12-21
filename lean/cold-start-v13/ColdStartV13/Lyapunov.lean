import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar part of the discrete Wasserstein current argument

Source: `cold-start-local-v13.tex`, §2, lines 344–416; iteration at lines 1706–1710.
This file does not assume the desired Lyapunov drift. It proves the algebraic
steps given explicit entropy, transport and current estimates; the analytic
estimates and the passage from conditional to unconditional means are separate
obligations. Primes on averaged scalar inputs indicate the mean after one step.
-/

namespace ColdStartV13.Lyapunov

/-- Lines 369–388. Both transport costs cancel. The scalars `zW`, `bW`, `bP`
are the three expectations against the optimal displacements, divided by
the step size. In the refresh identity `zW - bP = (ℓ/b)(Q₊/r - Q)`. -/
theorem transportCancellation {A h hx Rz Rb L zW bW bP gap vI : ℝ}
    (h₁ : Rb ≤ A - h - zW + Rz) (h₂ : Rz + h / 2 ≤ A - L + bW + Rb)
    (hplane : hx - gap - vI ≤ L + (bP - bW)) :
    zW - bP ≤ -hx / 2 + (A - hx) / 2 + 3 * (A - h) / 2 + gap + vI := by
  linarith only [h₁, h₂, hplane]

/-- Remove the varying multiplier `w = r b / ℓ ∈ [1/4, 1]` before averaging.
Here `err` is the nonnegative sum of the last four terms on line 388. -/
theorem removeWeight {qDiff w hx err : ℝ}
    (h₀ : 0 ≤ hx) (he : 0 ≤ err) (hl : 1 / 4 ≤ w) (hu : w ≤ 1)
    (hd : qDiff ≤ w * (-hx / 2 + err)) :
    qDiff ≤ -hx / 8 + err := by
  linarith only [hd, mul_le_mul_of_nonneg_right hl h₀, mul_le_mul_of_nonneg_right hu he]

/-- The shift costs at most `3 ξ sup |Q| ≤ 6 √(H_X K)`; give one half of the
remaining position drift to Young's inequality (lines 403–409). -/
theorem shiftYoung {hx k : ℝ} (h₀ : 0 ≤ hx) (hk : 0 ≤ k) :
    6 * Real.sqrt (hx * k) ≤ hx / 16 + 144 * k := by
  rw [Real.sqrt_mul h₀]
  nlinarith only [sq_nonneg (Real.sqrt hx - 48 * Real.sqrt k),
    Real.sq_sqrt h₀, Real.sq_sqrt hk]


/-- Inputs to the closing argument, with `B` the **unscaled** average Fenchel
gap, `hs` the corrected entropy, and `q` the current averaged over smoothing
variance. All hypotheses refer to a single input and its one-step averages. -/
structure Step (ξ ε₀ hx k R G B hs hs' q : ℝ) : Prop where
  ξ_pos : 0 < ξ
  ξ_le : ξ ≤ 1
  hx_nonneg : 0 ≤ hx
  k_nonneg : 0 ≤ k
  g_nonneg : 0 ≤ G
  gap_nonneg : 0 ≤ B
  reg : ξ * k ≤ R
  lower : (k + R) / 4 ≤ hs - hx
  upper : hs - hx ≤ 2 * (k + R)
  drop : hs' - hs + (R + G) / 4 + ξ * B ≤ ε₀ ^ 2 * (1 + (hx + k))
  current : |ξ * q| ≤ hx + k

variable {ξ ε₀ hx k R G B hs hs' q q' : ℝ}

/-- Scalar part of lines 396–397, using `ξ u ≤ ℓ² ≤ 4 b²` and (heat).
The hypothesis on `k'` follows from `ξ K₊ ≤ R₊ ≤ Gₛ`. -/
theorem heatLoss {Gₛ D k' u b It : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hg : 0 ≤ Gₛ) (hi : 0 ≤ It)
    (hu : ξ * u ≤ 4 * b ^ 2) (hk : ξ * k' ≤ Gₛ)
    (hh : b ^ 2 * It / 2 ≤ Gₛ) (hd : D ≤ Gₛ + k' + u * It / 2) :
    ξ * D ≤ 6 * Gₛ := by
  linarith only [mul_le_mul_of_nonneg_left hd hξ.le,
    mul_le_mul_of_nonneg_right hξ₁ hg, mul_le_mul_of_nonneg_right hu hi, hk, hh]

/-- Scalar Fisher-information estimate on line 407: `ξ v ≤ 2 ℓ²`,
`ℓ² I ≤ 128 R`. -/
theorem fisherLoss {v I ℓ : ℝ}
    (hi : 0 ≤ I) (hv : ξ * v ≤ 2 * ℓ ^ 2) (hr : ℓ ^ 2 * I ≤ 128 * R) :
    ξ * (v * I) ≤ 256 * R := by
  linarith only [mul_le_mul_of_nonneg_right hv hi, hr]

/-- Lines 398–400: `D₁ = Av Aₛ - H_X`; `k'` is the average post-step
conditional entropy. The bound keeps the noise coefficient equal to one. -/
theorem Step.meanLoss (s : Step ξ ε₀ hx k R G B hs hs' q) {D₁ k' : ℝ}
    (hk : ξ * k' ≤ G)
    (ha : D₁ ≤ G + k' + (hs' - hs) + (hs - hx)) :
    ξ * D₁ ≤ 4 * R + 2 * G + ε₀ ^ 2 * (1 + (hx + k)) := by
  have hR : 0 ≤ R := le_trans (mul_nonneg s.ξ_pos.le s.k_nonneg) s.reg
  have hN := mul_nonneg (sq_nonneg ε₀)
    (add_nonneg zero_le_one (add_nonneg s.hx_nonneg s.k_nonneg))
  have hdrop : hs' - hs ≤ ε₀ ^ 2 * (1 + (hx + k)) := by
    linarith only [s.drop, hR, s.g_nonneg, mul_nonneg s.ξ_pos.le s.gap_nonneg]
  linarith only [hk, s.reg, mul_le_mul_of_nonneg_left ha s.ξ_pos.le,
    mul_le_mul_of_nonneg_left hdrop s.ξ_pos.le,
    mul_le_mul_of_nonneg_left s.upper s.ξ_pos.le,
    mul_le_mul_of_nonneg_right s.ξ_le hR, mul_le_mul_of_nonneg_right s.ξ_le s.g_nonneg,
    mul_le_mul_of_nonneg_right s.ξ_le hN]

/-- Lines 403–412 with explicit constants. `D₂` and `vI` are means of
`Aₛ - h` and `v I`; `heatLoss` and `fisherLoss` are their pointwise inputs.
`hshift` is the analytic averaging/translation bound after `removeWeight`,
not a hypothesis about Lyapunov contraction. -/
theorem Step.meanCurrent (s : Step ξ ε₀ hx k R G B hs hs' q)
    {D₁ D₂ k' vI : ℝ} (hk : ξ * k' ≤ G)
    (ha : D₁ ≤ G + k' + (hs' - hs) + (hs - hx))
    (hd : ξ * D₂ ≤ 6 * G) (hi : ξ * vI ≤ 256 * R)
    (hshift : q' - q ≤ -hx / 8 + D₁ / 2 + 3 * D₂ / 2 + B + vI +
        6 * Real.sqrt (hx * k)) :
    ξ * (q' - q) ≤ -(ξ * hs) / 16 + 404 * (R + G + ξ * B + ε₀ ^ 2 * (1 + (hx + k))) := by
  have hR : 0 ≤ R := le_trans (mul_nonneg s.ξ_pos.le s.k_nonneg) s.reg
  have hN := mul_nonneg (sq_nonneg ε₀)
    (add_nonneg zero_le_one (add_nonneg s.hx_nonneg s.k_nonneg))
  linarith only [s.meanLoss hk ha, hd, hi, mul_le_mul_of_nonneg_left hshift s.ξ_pos.le,
    mul_le_mul_of_nonneg_left (shiftYoung s.hx_nonneg s.k_nonneg) s.ξ_pos.le,
    mul_le_mul_of_nonneg_left s.upper s.ξ_pos.le, s.reg,
    mul_le_mul_of_nonneg_right s.ξ_le hR, hR, s.g_nonneg,
    mul_nonneg s.ξ_pos.le s.gap_nonneg, hN]

/-- The functional on line 413 with `η = 1/2048`. -/
noncomputable def energy (ξ hs q : ℝ) : ℝ := hs + ξ * q / 2048

/-- Both comparisons in the conclusion of the discrete current lemma. -/
theorem Step.compare (s : Step ξ ε₀ hx k R G B hs hs' q) :
    hs / 2 ≤ energy ξ hs q ∧ energy ξ hs q ≤ 2 * hs := by
  have hR : 0 ≤ R := le_trans (mul_nonneg s.ξ_pos.le s.k_nonneg) s.reg
  obtain ⟨hl, hu⟩ := abs_le.mp s.current
  unfold energy
  constructor <;> linarith only [s.lower, s.hx_nonneg, hR, s.k_nonneg, hl, hu]

/-- Lines 413–415: absorption of the auxiliary dissipation and entropy-dependent
error terms. The smallness condition on `ε₀²/ξ` is explicit. -/
theorem Step.contract (s : Step ξ ε₀ hx k R G B hs hs' q)
    (hsmall : ε₀ ^ 2 ≤ ξ / 524288)
    (hcurrent : ξ * (q' - q) ≤ -(ξ * hs) / 16 +
        404 * (R + G + ξ * B + ε₀ ^ 2 * (1 + (hx + k)))) :
    energy ξ hs' q' ≤ (1 - ξ / 131072) * energy ξ hs q + 2 * ε₀ ^ 2 := by
  have hR : 0 ≤ R := le_trans (mul_nonneg s.ξ_pos.le s.k_nonneg) s.reg
  have hH : hx + k ≤ 4 * hs := by linarith only [s.lower, s.hx_nonneg, hR]
  have hs₀ : 0 ≤ hs := by linarith only [hH, s.hx_nonneg, s.k_nonneg]
  have hN := mul_nonneg (sq_nonneg ε₀)
    (add_nonneg zero_le_one (add_nonneg s.hx_nonneg s.k_nonneg))
  have habsorb :
      energy ξ hs' q' - energy ξ hs q ≤ -(ξ * hs) / 32768 +
        2 * (ε₀ ^ 2 * (1 + (hx + k))) := by
    unfold energy
    linarith only [s.drop, hcurrent, hN, hR, s.g_nonneg, mul_nonneg s.ξ_pos.le s.gap_nonneg]
  linarith only [habsorb, mul_le_mul_of_nonneg_left hH (sq_nonneg ε₀),
    mul_le_mul_of_nonneg_right hsmall hs₀, mul_le_mul_of_nonneg_left s.compare.2 s.ξ_pos.le]



/-- Scalar version of the conclusion at lines 344–347, conditional on exactly
the pre-Young estimates used above. The same constant works for every step. -/
theorem Step.kinetic (s : Step ξ ε₀ hx k R G B hs hs' q)
    {D₁ D₂ k' vI : ℝ} (hsmall : ε₀ ^ 2 ≤ ξ / 524288)
    (hk : ξ * k' ≤ G)
    (ha : D₁ ≤ G + k' + (hs' - hs) + (hs - hx))
    (hd : ξ * D₂ ≤ 6 * G) (hi : ξ * vI ≤ 256 * R)
    (hshift : q' - q ≤ -hx / 8 + D₁ / 2 + 3 * D₂ / 2 + B + vI +
        6 * Real.sqrt (hx * k)) :
    (hs / 2 ≤ energy ξ hs q ∧ energy ξ hs q ≤ 2 * hs) ∧
      energy ξ hs' q' ≤ (1 - ξ / 131072) * energy ξ hs q + 2 * ε₀ ^ 2 :=
  ⟨s.compare, s.contract hsmall (s.meanCurrent hk ha hd hi hshift)⟩

/-- Lines 1706–1708. Apply this to the unconditional means with
`rate = ξ / 131072` and `noise = 2 * ε₀ ^ 2` after taking expectations. -/
theorem iterate {V : ℕ → ℝ} {rate noise : ℝ} (hr : 0 < rate) (hr₁ : rate ≤ 1)
    (hn : 0 ≤ noise) (hV : 0 ≤ V 0)
    (hstep : ∀ j, V (j + 1) ≤ (1 - rate) * V j + noise) (j : ℕ) :
    V j ≤ Real.exp (-(j : ℝ) * rate) * V 0 + noise / rate := by
  induction j with
  | zero =>
    simpa using le_add_of_nonneg_right (a := V 0) (div_nonneg hn hr.le)
  | succ j ih =>
    have hrec := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr₁)
    have hprod : (1 - rate) * (Real.exp (-(j : ℝ) * rate) * V 0) ≤
        Real.exp (-((j + 1 : ℕ) : ℝ) * rate) * V 0 := by
      rw [Nat.cast_succ, show -((j : ℝ) + 1) * rate = -rate + -(j : ℝ) * rate by ring,
        Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-rate)])
        (mul_nonneg (Real.exp_pos _).le hV)
    have hid : rate * (noise / rate) = noise := by
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']
    linarith only [hstep j, hrec, hprod, hid]

end ColdStartV13.Lyapunov

