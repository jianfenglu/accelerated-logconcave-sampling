import ColdStartV13.StandardAxiomAudit
import ColdStartV13.Lyapunov
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact constants in v13's energy-to-entropy and final iteration. -/
namespace ColdStartV13.KineticTerminal
open ColdStartV13.Lyapunov
noncomputable section

/-- The chain-rule KL is at most eight times the corrected energy.
This is the precise comparison used before averaging over lengths. -/
theorem energy_to_kl {ξ ε hx k R G B hs hs' q : ℝ}
    (h : Step ξ ε hx k R G B hs hs' q) :
    0 ≤ energy ξ hs q ∧ hx+k ≤ 8*energy ξ hs q := by
  have hR : 0 ≤ R := (mul_nonneg h.ξ_pos.le h.k_nonneg).trans h.reg
  have hH : hx+k ≤ 4*hs := by linarith only [h.lower,hR,h.hx_nonneg]
  have hV := h.compare.1
  constructor
  · linarith only [hH,hV,h.hx_nonneg,h.k_nonneg]
  · linarith only [hH,hV]

/-- The initial O(dL) bound from the named Gaussian KL and
initial Fisher estimates, not an assumed initial energy bound. -/
theorem initial_energy_le {ξ ε H I d L Clog CI R G B hs hs' q : ℝ}
    (h : Step ξ ε H 0 R G B hs hs' q)
    (hI₀ : 0 ≤ I) (hd : 0 ≤ d) (hL : 1 ≤ L) (hCI : 0 ≤ CI)
    (hR : R = (1/32:ℝ)^2*I/128)
    (hH : H ≤ d*Clog*L/2) (hI : I ≤ CI*d) :
    energy ξ hs q ≤ (Clog+CI)*(d*L) := by
  have hA : energy ξ hs q ≤ 2*H + 4*R := by linarith only [h.compare.2,h.upper]
  have hB : 4*R ≤ I := by rw [hR]; nlinarith only [hI₀]
  have hC : CI*d ≤ CI*d*L := le_mul_of_one_le_right (mul_nonneg hCI hd) hL
  nlinarith only [hA,hB,hC,hH,hI]

/-- Explicit iteration from unconditional means, after taking expectations
over every sampled length. -/
theorem iterate_kl {V H : ℕ→ℝ} {ξ ε : ℝ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hV : 0 ≤ V 0)
    (hstep : ∀ n, V (n+1) ≤ (1-ξ/131072)*V n+2*ε^2)
    (hH : ∀ n, H n ≤ 8*V n) (n : ℕ) :
    H n ≤ 8*(Real.exp (-(n:ℝ)*(ξ/131072))*V 0+262144*ε^2/ξ) := by
  have h := iterate (V:=V) (rate:=ξ/131072) (noise:=2*ε^2) (by positivity)
    (by linarith) (by positivity) hV hstep n
  have hEq : 2*ε^2/(ξ/131072) = 262144*ε^2/ξ := by field_simp [hξ.ne']; ring
  rw [hEq] at h
  exact (hH n).trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- Exact exponential cutoff at N, written in terms of ε₀. -/
theorem exp_cutoff {ξ ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : 262144*(-Real.log ε) ≤ (N:ℝ)*ξ) :
    Real.exp (-(N:ℝ)*(ξ/131072)) ≤ ε^2 := by
  have h : -(N:ℝ)*(ξ/131072) ≤ 2*Real.log ε := by linarith
  exact (Real.exp_le_exp.mpr h).trans_eq (by
    simpa only [Nat.cast_ofNat,Real.exp_log hε] using Real.exp_nat_mul (Real.log ε) 2)

/-- N ξ ≥ A₀ L, ε₀ = 2^-L, and an explicit absolute choice of A₀ imply
the cutoff condition. -/
theorem scheduled_cutoff {ξ A L ε : ℝ} {N : ℕ}
    (hA : 262144 ≤ A) (hL : 0 ≤ L)
    (hε : ε = (2:ℝ)^(-L)) (hN : A*L ≤ (N:ℝ)*ξ) :
    262144*(-Real.log ε) ≤ (N:ℝ)*ξ := by
  have hlog : Real.log (2:ℝ) ≤ 1 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  rw [hε,Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left hlog hL
  nlinarith only [h,mul_le_mul_of_nonneg_right hA hL,hN]

/-- The two polynomial factors needed at the end of the v13 entropy proof
follow directly from the manuscript's small-growth display. -/
theorem smallGrowth_terminal {N ξ m dL ε A L : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hd : 0 ≤ dL) (hξ : 0 < ξ) (hε : 0 < ε)
    (hAL : 1 ≤ A*L) (hSched : A*L ≤ N*ξ)
    (hG : N+Real.sqrt (dL/m) ≤ ε^(-(1:ℝ)/16)) :
    dL ≤ ε^(-(1:ℝ)/8) ∧ ξ⁻¹ ≤ ε^(-(1:ℝ)/16) := by
  have hNd : ξ⁻¹ ≤ N := by
    rw [← one_div]
    exact (div_le_iff₀ hξ).2 (by linarith)
  have hN : 0 ≤ N := (inv_nonneg.mpr hξ.le).trans hNd
  have hS := Real.sqrt_nonneg (dL/m)
  have hB : Real.sqrt (dL/m) ≤ ε^(-(1:ℝ)/16) := by linarith
  have hp : 0 ≤ ε^(-(1:ℝ)/16) := (Real.rpow_pos_of_pos hε _).le
  have hSq := (sq_le_sq₀ hS hp).2 hB
  rw [Real.sq_sqrt (div_nonneg hd hm.le),← Real.rpow_natCast,← Real.rpow_mul hε.le,
    show (-(1:ℝ)/16)*(↑(2:ℕ):ℝ)= -(1:ℝ)/8 by norm_num] at hSq
  constructor
  · exact ((le_div_iff₀ hm).2 (mul_le_of_le_one_right hd hm₁)).trans hSq
  · linarith [hNd,hG,hS]

/-- With explicit constants, the final mean KL is at most 2 ε₀. The
smallness hypothesis is a single absolute ε₀ cutoff and is implied
by taking the manuscript's A₀ sufficiently large. -/
theorem terminal_kl_at_most_two {V H : ℕ→ℝ} {ξ ε C₀ dL : ℝ} {N : ℕ}
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hC : 0 ≤ C₀) (hV : 0 ≤ V 0) (hV₀ : V 0 ≤ C₀*dL)
    (hstep : ∀ n, V (n+1) ≤ (1-ξ/131072)*V n+2*ε^2)
    (hH : ∀ n, H n ≤ 8*V n)
    (hN : 262144*(-Real.log ε) ≤ (N:ℝ)*ξ)
    (hD : dL ≤ ε^(-(1:ℝ)/8)) (hInv : ξ⁻¹ ≤ ε^(-(1:ℝ)/16))
    (hTiny : 4*(C₀+262144)*Real.sqrt ε ≤ 1) :
    H N ≤ 2*ε := by
  have h₁ := iterate_kl hξ hξ₁ hV hstep hH N
  have hExp := exp_cutoff hε hN
  have hInit := hV₀.trans (mul_le_mul_of_nonneg_left hD hC)
  have hI : Real.exp (-(N:ℝ)*(ξ/131072))*V 0 ≤ C₀*(ε*Real.sqrt ε) := by
    refine (mul_le_mul_of_nonneg_right hExp hV).trans
      ((mul_le_mul_of_nonneg_left hInit (sq_nonneg ε)).trans ?_)
    have hPow : ε^2*ε^(-(1:ℝ)/8) ≤ ε*Real.sqrt ε := by
      have heq : ε*Real.sqrt ε = ε^((1:ℝ)+1/2) := by
        rw [Real.rpow_add hε,Real.rpow_one,← Real.sqrt_eq_rpow]
      rw [heq,← Real.rpow_natCast,← Real.rpow_add hε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hPow hC]
  have hNoise : 262144*ε^2/ξ ≤ 262144*(ε*Real.sqrt ε) := by
    have hPow : ε^2*ε^(-(1:ℝ)/16) ≤ ε*Real.sqrt ε := by
      have heq : ε*Real.sqrt ε = ε^((1:ℝ)+1/2) := by
        rw [Real.rpow_add hε,Real.rpow_one,← Real.sqrt_eq_rpow]
      rw [heq,← Real.rpow_natCast,← Real.rpow_add hε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_left hInv (sq_nonneg ε),hPow]
  nlinarith only [h₁,hI,hNoise,mul_le_mul_of_nonneg_right hTiny hε.le]

end
end ColdStartV13.KineticTerminal

#assert_standard_axioms ColdStartV13.KineticTerminal.exp_cutoff
#assert_standard_axioms ColdStartV13.KineticTerminal.scheduled_cutoff
#assert_standard_axioms ColdStartV13.KineticTerminal.smallGrowth_terminal
