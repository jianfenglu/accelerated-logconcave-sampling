import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebra of the score pairing (cold-start-local-v13.tex, §6)

These lemmas separate the deterministic inequalities from the analytic
claims about the Gaussian experiments. The variables for averaged
quantities below are real numbers. No score evolution, transport or
integrability assertion is encoded as an unconditional Lean theorem.
-/

namespace ColdStartV13.ScoreAlgebra

/-- §6, lines 1480–1487. The squared norm test for the row factoring the
interpolating observation through the lifted array at precision `p + 2`.
The proof allows the larger range `χ ≤ 2`, `h * (p + 2) ≤ 2`. -/
theorem observation_row_bound {χ h p : ℝ} (hχ : 0 ≤ χ) (hχ' : χ ≤ 2)
    (hh : 0 ≤ h) (hp : 0 < p) (hwindow : h * (p + 2) ≤ 2) :
    χ * h ^ 2 + (1 - χ * h) ^ 2 / (p + 2 - χ) ≤ 1 / p := by
  have hd : 0 < p + 2 - χ := by linarith
  have hsign := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ χ * h * p by positivity) (sub_nonpos.mpr hwindow)
  field_simp
  linarith only [hsign, hχ']

section Force

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fenchel gap with the additional squared force error of §2,
lines 215–226. The force at `x` is `g`, and `q` is the comparison slope. -/
noncomputable def forceGap (V : E → ℝ) (x g q : E) (ξ : ℝ) : ℝ :=
  V x + sSup (Set.range (fun z => inner ℝ q z - V z)) - inner ℝ q x +
    ‖q - g‖ ^ 2 / (2 * ξ)

/-- §6, lines 1634–1641. Exact excess of squared transported force over
twice the scaled gap. A supporting slope at `y` realizes the supremum;
the formula needs no smoothness, nor an optimizer existence postulate. -/
theorem gap_force_identity {V : E → ℝ} {x y g q : E} {ξ : ℝ}
    (hξ : 0 < ξ) (hy : ∀ z, V y + inner ℝ q (z - y) ≤ V z) :
    ‖ξ • y + q - ξ • x - g‖ ^ 2 - 2 * ξ * forceGap V x g q ξ =
      ξ ^ 2 * ‖y - x‖ ^ 2 + 2 * ξ * (V y - V x - inner ℝ g (y - x)) := by
  have hm : IsGreatest (Set.range (fun z => inner ℝ q z - V z))
      (inner ℝ q y - V y) := by
    refine ⟨⟨y, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz := hy z
    rw [inner_sub_right] at hz
    dsimp
    linarith only [hz]
  have hv : ξ • y + q - ξ • x - g = ξ • (y - x) + (q - g) := by
    rw [smul_sub]
    abel
  rw [hv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_comm (q - g) (y - x), inner_sub_left,
    inner_sub_right q, forceGap, hm.csSup_eq, mul_add,
    mul_div_cancel₀ _ (show 2 * ξ ≠ 0 by positivity)]
  ring

/-- Equation (gap-force), valid in every real inner-product space. -/
theorem gap_force {V : E → ℝ} {x y g q : E} {ξ : ℝ}
    (hξ : 0 < ξ) (hx : ∀ z, V x + inner ℝ g (z - x) ≤ V z)
    (hy : ∀ z, V y + inner ℝ q (z - y) ≤ V z) :
    2 * ξ * forceGap V x g q ξ ≤ ‖ξ • y + q - ξ • x - g‖ ^ 2 := by
  rw [← sub_nonneg, gap_force_identity hξ hy]
  have hs : 0 ≤ V y - V x - inner ℝ g (y - x) := by linarith only [hx y]
  positivity

end Force


section OneStep

/-- The functional used in Proposition (step), line 1681. -/
noncomputable def sharp (H R α C : ℝ) : ℝ := H + R / 2 - α * C

/-- Functional comparison, lines 1681–1683. With ℓ = 1/32 the coefficient
of I in R is 1/131072. The pairing hypothesis is what the bound on C
and sufficiently small α must supply. -/
theorem sharp_bounds {H HX K R I α C : ℝ}
    (hH : H - HX = K) (hK : 0 ≤ K) (hI : 0 ≤ I) (hR : I / 131072 ≤ R)
    (hpair : (α * C) ^ 2 ≤ K * I / 262144) :
    (K + R) / 4 ≤ sharp H R α C - HX ∧ sharp H R α C - HX ≤ 2 * (K + R) := by
  have hs : (α * C) ^ 2 ≤ (K / 2 + I / 524288) ^ 2 := by
    linarith only [hpair, sq_nonneg (K / 2 - I / 524288)]
  have hpos : 0 ≤ K / 2 + I / 524288 := by positivity
  have hu := le_of_sq_le_sq hs hpos
  have hl := le_of_sq_le_sq (a := -(α * C)) (by rw [neg_sq]; exact hs) hpos
  unfold sharp
  constructor <;> linarith only [hH, hK, hI, hR, hl, hu]

/-- Lines 1684–1693, before absorption. All quantities at the next time
(the primed variables) are already averaged. The four errors may differ;
the signed quadrature defect Q cancels *without* any sign condition. -/
theorem combine_score_estimates
    {H H' R R' C C' α G A Q D M F eA eP eB eF : ℝ}
    (hα : 0 ≤ α) (hdiss : A - H' = G)
    (hheat : R' ≤ G)
    (hagg : A - H ≤ Q + eA)
    (hproject : D - M / 8 - eP ≤ C' - C)
    (hbudget : α * M / 2 - eB ≤ α * D - Q)
    (hpressure : F ≤ eF) :
    sharp H' R' α C' - sharp H R α C + F ≤
      -(R + G) / 2 - 3 * α * M / 8 + (eA + α * eP + eB + eF) := by
  unfold sharp
  linarith only [hdiss, hheat, hagg, mul_le_mul_of_nonneg_left hproject hα,
    hbudget, hpressure]

/-- Sufficient quantitative absorption thresholds for lines 1694–1697.
Write δ = ε₀², Z = ξ K, aL = α O_L(1), bq = O_q(√a), cξ = O_q(ξ).
The error E may be the sum of the four error terms in `combine_score_estimates`. -/
theorem absorb_score_errors {I Z R G M T δ α E aL bq cξ : ℝ}
    (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hG : 0 ≤ G) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hR : R = I / 131072 + Z) (hT : T = M + I + Z + δ)
    (herr : E ≤ aL * (R + G + δ) + bq * T + cξ * Z)
    (haL : aL ≤ 1 / 8) (hbI : 131072 * bq ≤ 1 / 8)
    (hbM : bq ≤ 3 * α / 8) (hbZ : bq + cξ ≤ 1 / 8) :
    E ≤ (R + G + δ) / 4 + 3 * α * M / 8 := by
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hL := mul_le_mul_of_nonneg_right haL (show 0 ≤ R + G + δ by positivity)
  have hδ' := mul_le_mul_of_nonneg_right (show bq ≤ 1 / 8 by linarith only [hbI]) hδ
  rw [hT] at herr
  linarith only [herr, hR, hG, hL, hδ', mul_le_mul_of_nonneg_right hbI hI,
    mul_le_mul_of_nonneg_right hbM hM, mul_le_mul_of_nonneg_right hbZ hZ]

/-- The scalar implication to (edrop), not the analytic inputs.
F represents ξ times the average Fenchel gap. -/
theorem score_edrop
    {H H' R R' C C' α G A Q D M F eA eP eB eF I Z T ε₀ aL bq cξ : ℝ}
    (hα : 0 ≤ α) (hdiss : A - H' = G)
    (hheat : R' ≤ G)
    (hagg : A - H ≤ Q + eA)
    (hproject : D - M / 8 - eP ≤ C' - C)
    (hbudget : α * M / 2 - eB ≤ α * D - Q)
    (hpressure : F ≤ eF)
    (hH : 0 ≤ H) (hI : 0 ≤ I) (hZ : 0 ≤ Z) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hR : R = I / 131072 + Z) (hT : T = M + I + Z + ε₀ ^ 2)
    (herr : eA + α * eP + eB + eF ≤ aL * (R + G + ε₀ ^ 2) + bq * T + cξ * Z)
    (haL : aL ≤ 1 / 8) (hbI : 131072 * bq ≤ 1 / 8)
    (hbM : bq ≤ 3 * α / 8) (hbZ : bq + cξ ≤ 1 / 8) :
    sharp H' R' α C' - sharp H R α C + (R + G) / 4 + F ≤ ε₀ ^ 2 * (1 + H) := by
  have hsum := combine_score_estimates (R := R) hα hdiss hheat hagg hproject hbudget hpressure
  have habs := absorb_score_errors hI hZ hG hM (sq_nonneg ε₀) hR hT herr haL hbI hbM hbZ
  linarith only [hsum, habs, sq_nonneg ε₀, mul_nonneg (sq_nonneg ε₀) hH]

end OneStep

end ColdStartV13.ScoreAlgebra

