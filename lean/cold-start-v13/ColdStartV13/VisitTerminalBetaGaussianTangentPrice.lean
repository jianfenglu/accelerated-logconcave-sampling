import ColdStartV13.VisitTerminalBetaGaussianDensityJet

namespace ColdStartV13.VisitTerminalBetaGaussianTangentPrice
open Real
open ColdStartV13.VisitTerminalBetaGaussianJet
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative time derivative of the normalized physical Gaussian
likelihood: one uniform local quadratic polynomial, valid before
projection and applicable to original raw Tame density. This is only a
differentiation envelope, never charged in the manuscript L² estimate. -/
theorem actual (χ b k : ℝ) (z : E×E) (o : E) {h M N L t : ℝ}
    (hh : 0<h) (hV : h≤var χ b) (ht : 0≤t) (hM : 0≤M) (hN : 0≤N)
    (hm : ‖center z b‖≤M*t) (hd : ‖centerDeriv z b‖≤N*t)
    (hL : |varDeriv χ b|≤L) :
    |rate χ b z o+k*varDeriv χ b/(var χ b)| ≤
      (((M+1)*N)/h+((M+1)^2*L)/(2*h^2)+ |k| *L/h)*(1+t+‖o‖)^2 := by
  let v := var χ b
  let R := center z b-o
  let D := centerDeriv z b
  let u := 1+t+‖o‖
  have hu : 0≤u := by dsimp [u];positivity
  have hut : t≤u := by dsimp [u];linarith [norm_nonneg o]
  have hu₁ : 1≤u := by dsimp [u];linarith [norm_nonneg o]
  have hv : 0<v := hh.trans_le hV
  have hLp : 0≤L := (abs_nonneg _).trans hL
  have hR : ‖R‖≤(M+1)*u := by
    dsimp only [R]
    refine (norm_sub_le _ _).trans ((add_le_add hm (le_refl ‖o‖)).trans ?_)
    dsimp [u]; nlinarith only [hM,ht,norm_nonneg o,mul_nonneg hM (norm_nonneg o)]
  have hD : ‖D‖≤N*u := hd.trans (mul_le_mul_of_nonneg_left hut hN)
  have hLIN : |(-inner ℝ R D)/v|≤(((M+1)*N)/h)*u^2 := by
    rw [abs_div,abs_neg,abs_of_pos hv]
    apply ((div_le_div_of_nonneg_left (abs_nonneg _) hh hV)).trans
    apply (div_le_iff₀ hh).2
    have h₁ := (abs_real_inner_le_norm R D).trans
      (mul_le_mul hR hD (norm_nonneg _) (by positivity))
    convert h₁ using 1
    field_simp [hh.ne']
  have hQUAD : |‖R‖^2*varDeriv χ b/(2*v^2)|≤(((M+1)^2*L)/(2*h^2))*u^2 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0≤2*v^2)]
    have hDeno : 2*h^2≤2*v^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le hV 2) (by norm_num)
    refine ((div_le_div_of_nonneg_left (by positivity) (by positivity : 0<2*h^2)) hDeno).trans ?_
    apply (div_le_iff₀ (show 0<2*h^2 by positivity)).2
    have h₁ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hR 2) hL (abs_nonneg _) (by positivity)
    convert h₁ using 1
    field_simp [hh.ne']
  have hNORM : |k*varDeriv χ b/v|≤(|k| *L/h)*u^2 := by
    rw [abs_div,abs_mul,abs_of_pos hv]
    exact ((div_le_div_of_nonneg_left (by positivity) hh hV).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hh.le)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu₁))
  change |(-inner ℝ R D)/v + ‖R‖^2*varDeriv χ b/(2*v^2)+k*varDeriv χ b/v|≤_
  have h := (abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hLIN hQUAD)) hNORM)
  simpa only [add_mul] using h

end
end ColdStartV13.VisitTerminalBetaGaussianTangentPrice
#print axioms ColdStartV13.VisitTerminalBetaGaussianTangentPrice.actual
