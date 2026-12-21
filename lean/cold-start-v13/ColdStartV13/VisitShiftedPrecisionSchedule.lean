import ColdStartV13.Precision
import ColdStartV13.VisitScaledPrecisionGain
import ColdStartV13.VisitMatrixEntropyEndpoints

/-! Actual integer precision windows and §1 dyadic data instantiate
the Appendix B spectral thresholds. A truncated lower window does not
move the upper two-shifted window. -/
namespace ColdStartV13.VisitShiftedPrecisionSchedule
open Real Set
open ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.Precision
noncomputable section

def pStar (L : ℕ) : ℝ := 100*(L:ℝ)+10

def lowerLeft (j : ℕ) : ℝ := 10+(j:ℝ)

def clippedRight (j : ℕ) (h : ℝ) : ℝ := min (lowerLeft j+1) h⁻¹

theorem log_linear_precision_le {L v : ℝ} (hL : 32 ≤ L) (hv₀ : 0 < v)
    (hv : v ≤ 100*L+13) : log v ≤ L := by
  apply (log_le_iff_le_exp hv₀).mpr
  let x := L/4
  have hx : 8 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hx3 : (8:ℝ)^3 ≤ x^3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hx4 : 512*x ≤ x^4 := by
    have hc := mul_le_mul_of_nonneg_right hx3 hx0
    nlinarith
  have hpow : x^4 ≤ (x+1)^4 := pow_le_pow_left₀ hx0 (by linarith) 4
  have hExp : (x+1)^4 ≤ exp L := by
    have h4exp : exp L = (exp x)^4 := by
      conv_lhs => rw [show L = (4:ℕ)*x by push_cast; dsimp [x]; ring,exp_nat_mul]
    rw [h4exp]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp x) 4
  exact hv.trans ((show 100*L+13 ≤ 512*x by dsimp [x] at hx ⊢; linarith).trans
    (hx4.trans (hpow.trans hExp)))

theorem precision_bits_at_least_32 {A K s : ℕ} (hA : 1 ≤ A) (hK : 16 ≤ K)
    (hKs : K=2^s) : 32 ≤ bits A K s := by
  have hs := exponent_ge_four hK hKs
  unfold bits
  have ht : 4 ≤ s*A := le_trans hs (Nat.le_mul_of_pos_right _ hA)
  exact (by decide : 32 ≤ 16^2*4).trans (Nat.mul_le_mul (Nat.pow_le_pow_left hK 2) ht)

theorem log_actual_dimension_le {I : Type*} [Fintype I] {A K s : ℕ} (hA : 1 ≤ A)
    (hKs : K=2^s) (hd₀ : 0 < dimension I) (hd : dimension I ≤ W K) :
    log (dimension I) ≤ bits A K s := by
  have hk : (K:ℝ) = (2:ℝ)^s := by exact_mod_cast hKs
  apply (log_le_log hd₀ hd).trans
  have hSA : s ≤ s*A := Nat.le_mul_of_pos_right s hA
  have hl : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  unfold W bits
  rw [Real.log_pow,hk,Real.log_pow]
  push_cast
  have hl' : (s:ℝ)*log (2:ℝ) ≤ s*A := by
    calc
      _ ≤ (s:ℝ)*1 := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by simpa only [mul_one,Nat.cast_mul] using (Nat.cast_le.mpr hSA : (s:ℝ) ≤ (s*A:ℕ))
  exact mul_le_mul_of_nonneg_left hl' (by positivity)

theorem shift_schedule_bounds {A K s j : ℕ} (hA : 1 ≤ A) (hK : 16 ≤ K)
    (hKs : K=2^s) (hj : j<100*bits A K s) {u v : ℝ} (hu : u ∈ Icc (lowerLeft j) (lowerLeft j+1))
    (hv : v ∈ Icc (lowerLeft j+2) (lowerLeft j+3)) :
    let L : ℝ := bits A K s
    1 ≤ L ∧ 10 ≤ lowerLeft j ∧ lowerLeft j ≤ u ∧ u < v ∧ u-lowerLeft j ≤ 1 ∧ log v ≤ L := by
  dsimp only
  have hL : (32:ℝ) ≤ bits A K s := by exact_mod_cast precision_bits_at_least_32 hA hK hKs
  have hj' : (j:ℝ) ≤ 100*(bits A K s:ℝ) := by exact_mod_cast hj.le
  have ha : 10 ≤ lowerLeft j := by unfold lowerLeft; linarith [show 0 ≤ (j:ℝ) by positivity]
  refine ⟨by linarith,ha,hu.1,by linarith [hu.2,hv.1],by linarith [hu.2],?_⟩
  exact log_linear_precision_le hL (by linarith [hv.1])
    (by unfold lowerLeft at hv; linarith [hv.2])

theorem clipped_upper_window {j : ℕ} {h v : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1/10)
    (hne : lowerLeft j ≤ h⁻¹) (hv : v ∈ Icc (lowerLeft j+2) (lowerLeft j+3)) :
    clippedRight j h ∈ Icc (lowerLeft j) (lowerLeft j+1) ∧
      clippedRight j h < v ∧ h*(v+2) ≤ 3/2 := by
  have hr₁ : clippedRight j h ≤ lowerLeft j+1 := min_le_left .. 
  have hza : lowerLeft j*h ≤ 1 := (le_div_iff₀ hh).1 (by simpa only [one_div] using hne)
  refine ⟨⟨le_min (by linarith) hne,hr₁⟩,by linarith [hv.1],?_⟩
  calc
    h*(v+2) ≤ h*(lowerLeft j+5) := mul_le_mul_of_nonneg_left (by linarith [hv.2]) hh.le
    _ ≤ 3/2 := by nlinarith

theorem ε₀_spectral_target {A K s : ℕ} (hK : 16 ≤ K) (hKs : K=2^s) (C : ℝ) :
    (ε₀ A K)^(-C) = (2:ℝ)^((bits A K s:ℝ)*C) := by
  rw [ε₀_dyadic hK hKs,←Real.rpow_natCast,←Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),
    ←Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

end
end ColdStartV13.VisitShiftedPrecisionSchedule
open ColdStartV13.VisitShiftedPrecisionSchedule
#print axioms shift_schedule_bounds
#print axioms log_actual_dimension_le
#print axioms clipped_upper_window
#print axioms ε₀_spectral_target
