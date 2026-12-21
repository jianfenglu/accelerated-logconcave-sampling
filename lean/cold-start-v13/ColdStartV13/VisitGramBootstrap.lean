import ColdStartV13.SpectralEntropy
import Mathlib.Tactic.FieldSimp

/-!
# Closing the Appendix B dimension-free bootstrap through Gram tests

The input is a bounded class of energy ratios, e.g. obtained first
with a dimension-dependent constant, and existence of arbitrarily
accurate smoothed Gram reweight tests in that class. The conclusion
removes the dimension factor without assuming an attained optimum.
-/

namespace ColdStartV13.VisitGramBootstrap

open Real Set

noncomputable section

theorem bootstrap_over_tests {X : Type*} [Nonempty X]
    (A E : X → ℝ) (hA : ∀ x, 0 ≤ A x) (hE : ∀ x, 0 ≤ E x)
    (hZero : ∀ x, E x = 0 → A x = 0)
    (hFinite : BddAbove (range fun x => A x/E x))
    (hTest : ∀ (x : X) (η : ℝ), 0 < η → ∃ y : X,
      E y ≤ 12*E x ∧
      A x ≤ E x+2*√(E x)*√(A x)+(√(E x)+η)*√(A y)) :
    ∀ x, A x ≤ 38*E x := by
  classical
  let C := sSup (range fun x => A x/E x)
  have hSup x : A x/E x ≤ C := le_csSup hFinite (mem_range_self x)
  have hC : 0 ≤ C := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (div_nonneg (hA x) (hE x)).trans (hSup x)
  have hRaw (x : X) : A x ≤ C*E x := by
    rcases eq_or_lt_of_le (hE x) with h | h
    · rw [hZero x h.symm,← h, mul_zero]
    · exact (div_le_iff₀ h).mp (hSup x)
  have hS : ∀ x, A x ≤ E x+2*√(E x)*√(A x)+√(E x)*√(C*(12*E x)) := by
    intro x
    let D := √(C*(12*E x))
    have hD : 0 ≤ D := sqrt_nonneg _
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hEps : 0 < δ/(1+D) := div_pos hδ (by linarith)
    obtain ⟨y,hY,ha⟩ := hTest x _ hEps
    have hM : A y ≤ C*(12*E x) := (hRaw y).trans (mul_le_mul_of_nonneg_left hY hC)
    have hh : √(A y) ≤ D := sqrt_le_sqrt hM
    have hd : (δ/(1+D))*D ≤ δ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
    have hT := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ √(E x)+δ/(1+D))
    linarith only [ha,hT,hd]
  have hEstimate (x : X) : A x/E x ≤ 1+6*√C := by
    rcases eq_or_lt_of_le (hE x) with h | h
    · rw [← h,div_zero]
      positivity
    have hx : √(A x) ≤ √C*√(E x) := by
      rw [← Real.sqrt_mul hC]
      exact sqrt_le_sqrt (hRaw x)
    have hAlt : √(C*(12*E x)) ≤ 4*√C*√(E x) := by
      rw [show C*(12*E x) = 12*(C*E x) by ring,Real.sqrt_mul (by norm_num : 0 ≤ (12:ℝ)),
        Real.sqrt_mul hC,mul_assoc]
      have hh : √(12:ℝ) ≤ 4 := (Real.sqrt_le_iff).2 (by norm_num)
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    apply (div_le_iff₀ h).2
    calc
      _ ≤ E x+2*√(E x)*√(A x)+√(E x)*√(C*(12*E x)) := hS x
      _ ≤ E x+2*√(E x)*(√C*√(E x))+√(E x)*(4*√C*√(E x)) := by gcongr
      _ = (1+6*√C)*E x := by
        have hSq := Real.sq_sqrt h.le
        nlinarith only [congrArg (fun z : ℝ => z*√C) hSq]
  have hRec : C ≤ 1+6*√C :=
    csSup_le (range_nonempty _) (fun _ ⟨x,hx⟩ => hx ▸ hEstimate x)
  have hFin : C ≤ 38 := (SpectralEntropy.adjoint_bootstrap hC hRec).trans (by norm_num)
  intro x
  exact (hRaw x).trans (mul_le_mul_of_nonneg_right hFin (hE x))

end
end ColdStartV13.VisitGramBootstrap
