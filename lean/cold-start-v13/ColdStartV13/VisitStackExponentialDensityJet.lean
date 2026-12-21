import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ColdStartV13.VisitStackExponentialDensityJet
open Real
open scoped ContDiff
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem norm_exp_jet (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n exp x‖=exp x := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := congrFun (iteratedDeriv_exp_const_mul n 1) x
  simp only [one_mul,one_pow] at h
  rw [h,Real.norm_of_nonneg (exp_pos _).le]

/-- Log-density derivative envelopes imply polynomial density ratios
of every given order before the actual Gaussian coordinates are
marginalized. This uses the same density on both sides. -/
theorem exp_ratio (g : X→ℝ) (hg : ContDiff ℝ ω g) {n m : ℕ} {C : ℝ} (hC : 1≤C)
    (h : ∀ k,1≤k→k≤n→∀ x,‖iteratedFDeriv ℝ k g x‖≤C*(1+‖x‖)^m) (x : X) :
    ‖iteratedFDeriv ℝ n (fun y=>exp (g y)) x‖≤
      (n.factorial:ℝ)*C^n*(1+‖x‖)^(m*n)*exp (g x) := by
  let A := C*(1+‖x‖)^m
  have hA : 1≤A := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (by linarith [norm_nonneg x]))
  have hh (k : ℕ) (hk : 1≤k) (hkn : k≤n) :
      ‖iteratedFDeriv ℝ k g x‖≤A^k :=
    (h k hk hkn x).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hk)
  have hF (k : ℕ) (_hk : k≤n) : ‖iteratedFDeriv ℝ k exp (g x)‖≤exp (g x) :=
    (norm_exp_jet k (g x)).le
  refine (norm_iteratedFDeriv_comp_le (Real.contDiff_exp (n:=ω)) hg
    (by simp : (n:ℕ∞ω)≤ω) x hF hh).trans_eq ?_
  dsimp [A]
  rw [mul_pow,←pow_mul]
  ring

#print axioms exp_ratio
end
end ColdStartV13.VisitStackExponentialDensityJet
