import ColdStartV13.ActualGaussianSubgradient

/-! # Finite actual posterior entropy from an upper Gaussian density envelope -/
namespace ColdStartV13.PosteriorEntropyEnvelope

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.GaussianFiberTails
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_volume_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a*‖x‖^2)) volume := by
  let v := (2*a)⁻¹
  have hv : 0 < v := by dsimp [v]; positivity
  have hh := quadratic_integrable hv (0:E)
  have he : (fun x : E => Real.exp (-quadratic v 0 x)) = fun x => Real.exp (-a*‖x‖^2) := by
    funext x
    unfold quadratic v
    rw [inv_inv,sub_zero]
    congr 1
    ring
  rwa [he] at hh

theorem gibbs_potential_integrable_of_jet {W : E → ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hB : GaussianJetBound (normalizedDensity W)) :
    Integrable W (gibbs W) := by
  obtain ⟨_,_,C,c,hC,hc,hD⟩ := hB
  let Z := partition W
  let A := max (Z*C) 1
  have hZ : 0 < Z := partition_pos hW hIW
  have hA : 1 ≤ A := le_max_right _ _
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hEnv (x : E) : Real.exp (-W x) ≤ A*Real.exp (-c*‖x‖^2) := by
    have h := (le_max_left _ _).trans (hD x)
    rw [Real.norm_of_nonneg (density_positive hW hIW x).le] at h
    change Real.exp (-W x)/Z ≤ C*Real.exp (-c*‖x‖^2) at h
    have h₁ := (div_le_iff₀ hZ).mp h
    calc
      Real.exp (-W x) ≤ (C*Real.exp (-c*‖x‖^2))*Z := h₁
      _ = (Z*C)*Real.exp (-c*‖x‖^2) := by ring
      _ ≤ A*Real.exp (-c*‖x‖^2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have hHalf (x : E) : Real.exp (-W x/2) ≤ A*Real.exp (-(c/2)*‖x‖^2) := by
    have he₁ : Real.exp (-W x/2)^2 = Real.exp (-W x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have he₂ : (A*Real.exp (-(c/2)*‖x‖^2))^2 = A^2*Real.exp (-c*‖x‖^2) := by
      rw [mul_pow,← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [he₁,he₂]
    refine (hEnv x).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) hAp.le]
  have hCap (x : E) : Real.exp (-W x) ≤ A :=
    (hEnv x).trans (mul_le_of_le_one_right hAp.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))))
  have hMajor (x : E) : ‖Real.exp (-W x)*W x‖ ≤
      (A*A)*Real.exp (-c*‖x‖^2)+(2*A)*Real.exp (-(c/2)*‖x‖^2) := by
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_eq_abs]
    by_cases hx : 0 ≤ W x
    · rw [abs_of_nonneg hx]
      have hh : W x ≤ 2*Real.exp (W x/2) := by
        have h := (le_add_of_nonneg_right (a:=W x/2) zero_le_one).trans (Real.add_one_le_exp (W x/2))
        linarith only [h]
      calc
        Real.exp (-W x)*W x ≤ Real.exp (-W x)*(2*Real.exp (W x/2)) :=
          mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
        _ = 2*Real.exp (-W x/2) := by rw [mul_left_comm,← Real.exp_add]; congr 2; ring
        _ ≤ (2*A)*Real.exp (-(c/2)*‖x‖^2) := by linarith only [hHalf x]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [abs_of_neg (lt_of_not_ge hx)]
      have h := (le_add_of_nonneg_right (a:=(-W x)) zero_le_one).trans (Real.add_one_le_exp (-W x))
      have ht := h.trans (hCap x)
      calc
        Real.exp (-W x)*(-W x) ≤ Real.exp (-W x)*A :=
          mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
        _ ≤ (A*A)*Real.exp (-c*‖x‖^2) := by
          nlinarith only [mul_le_mul_of_nonneg_right (hEnv x) hAp.le]
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hJ := ((gaussian_volume_integrable (E:=E) hc).const_mul (A*A)).add
    ((gaussian_volume_integrable (E:=E) (show 0<c/2 by positivity)).const_mul (2*A))
  have hI : Integrable (fun x => Real.exp (-W x)*W x) (volume : Measure E) :=
    hJ.mono' (hW.neg.rexp.mul hW).aestronglyMeasurable (Eventually.of_forall hMajor)
  exact (integrable_tilted_iff hIW W).mpr hI

end
end ColdStartV13.PosteriorEntropyEnvelope
