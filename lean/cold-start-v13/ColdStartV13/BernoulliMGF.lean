import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Real Set

namespace ColdStartV13

/-- The Bernoulli instance of Hoeffding's lemma, by completing the square
in the second derivative. This keeps the entropy-to-TV step independent
of the full sub-Gaussian and conditional-expectation machinery. -/
theorem bernoulli_log_mgf_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    log (1 - q + q * exp t) ≤ q * t + t ^ 2 / 8 := by
  let Z (u : ℝ) := 1 - q + q * exp u
  have hZ (u : ℝ) : 0 < Z u := by
    rcases hq.eq_or_lt with h|h
    · simp [Z, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hq') (mul_pos h (exp_pos _))
  have dZ (u : ℝ) : HasDerivAt Z (q * exp u) u :=
    ((hasDerivAt_exp u).const_mul q).const_add (1 - q)
  let F (u : ℝ) := q * u + u ^ 2 / 8 - log (Z u)
  let G (u : ℝ) := q + u / 4 - (q * exp u) / Z u
  have dF (u : ℝ) : HasDerivAt F (G u) u := by
    have du := hasDerivAt_id' u
    convert ((du.const_mul q).add ((du.pow 2).div_const 8)).sub
      ((dZ u).log (hZ u).ne') using 1
    dsimp [G]
    ring
  have dG (u : ℝ) : HasDerivAt G ((q * exp u / Z u - 1 / 2) ^ 2) u := by
    convert (((hasDerivAt_id' u).div_const 4).const_add q).sub
      (((hasDerivAt_exp u).const_mul q).div (dZ u) (hZ u).ne') using 1
    field_simp [(hZ u).ne']
    ring
  have hG := monotone_of_hasDerivAt_nonneg dG (fun u => sq_nonneg _)
  have h0 : G 0 = 0 := by simp [G, Z]
  have h1 : F 0 = 0 := by simp [F, Z]
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun u => (dF u).continuousAt)
  have ht : F 0 ≤ F t := by
    rcases le_total 0 t with ht | ht
    · have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hFc.continuousOn
        (fun u _ => (dF u).hasDerivWithinAt) (fun _ hu => h0 ▸ hG (mem_Ici.mp (interior_subset hu)))
      exact h (mem_Ici.mpr le_rfl) ht ht
    · have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0 : ℝ)) hFc.continuousOn
        (fun u _ => (dF u).hasDerivWithinAt) (fun _ hu => h0 ▸ hG (mem_Iic.mp (interior_subset hu)))
      exact h ht (mem_Iic.mpr le_rfl) ht
  rw [h1] at ht
  exact sub_nonneg.mp ht

end ColdStartV13
