import ColdStartV13.PosteriorGaussianJets
import ColdStartV13.GibbsMode

/-! # The manuscript's Gaussian envelope and polynomial score growth imply
the first-jet condition used by multidimensional Knothe rearrangement. -/
namespace ColdStartV13.SourceGaussianTails

open MeasureTheory InnerProductSpace Set
open ColdStartV13.GaussianFiberTails ColdStartV13.EntropyJacobian
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsMode
open scoped RealInnerProductSpace

noncomputable section

theorem polynomial_absorbed_in_gaussian {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ B > (0:ℝ), ∀ r ≥ 0, (1+r)^k * Real.exp (-c*r^2) ≤ B*Real.exp (-(c/2)*r^2) := by
  let ε := c/(2*((k:ℝ)+1))
  let A := 1+ε⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr hε.le)
  refine ⟨A^k,by positivity,?_⟩
  intro r hr
  have hx : r ≤ ε⁻¹+ε*r^2 := by
    have h₁ : ε*r ≤ 1+ε^2*r^2 := by nlinarith only [sq_nonneg (ε*r-1/2)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hε).le
    rw [← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul] at h₂
    have h₃ : ε⁻¹*(1+ε^2*r^2)=ε⁻¹+ε*r^2 := by field_simp [hε.ne']
    rwa [h₃] at h₂
  have hAε : ε ≤ A*ε := le_mul_of_one_le_left hε.le hA1
  have hBase : 1+r ≤ A*Real.exp (ε*r^2) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε*r^2)) hA.le
    have hz := mul_le_mul_of_nonneg_right hAε (sq_nonneg r)
    dsimp only [A] at *
    linarith only [h,hz,hx]
  have hP := pow_le_pow_left₀ (show 0 ≤ 1+r by linarith) hBase k
  rw [mul_pow,← Real.exp_nat_mul] at hP
  have hK : (k:ℝ)*ε ≤ c/2 := by
    calc
      (k:ℝ)*ε = (c/2)*((k:ℝ)/((k:ℝ)+1)) := by
        dsimp [ε]
        field_simp
      _ ≤ c/2 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hBound : (k:ℝ)*(ε*r^2)+(-c*r^2) ≤ -(c/2)*r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg r)]
  calc
    (1+r)^k * Real.exp (-c*r^2) ≤
        (A^k*Real.exp ((k:ℝ)*(ε*r^2)))*Real.exp (-c*r^2) :=
      mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
    _ = A^k * Real.exp ((k:ℝ)*(ε*r^2)+(-c*r^2)) := by rw [Real.exp_add,mul_assoc]
    _ ≤ A^k*Real.exp (-(c/2)*r^2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBound) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exactly the type of estimates stated in the v13 regularity paragraph:
a Gaussian upper density bound and polynomial growth of its derivative
relative to density. No lower Gaussian envelope is needed here. -/
theorem gaussian_jet_of_polynomial_ratio {p : E → ℝ}
    (hp : ContDiff ℝ 1 p) (hpos : ∀ x, 0 < p x)
    {C c D : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 ≤ D) (k : ℕ)
    (hTop : ∀ x, p x ≤ C*Real.exp (-c*‖x‖^2))
    (hRat : ∀ x, ‖fderiv ℝ p x‖ ≤ (D*(1+‖x‖)^k)*p x) :
    GaussianJetBound p := by
  obtain ⟨B,hB,hK⟩ := polynomial_absorbed_in_gaussian hc k
  have hS : 0 ≤ D*C*B := by positivity
  refine ⟨hp,hpos,C+D*C*B,c/2,by linarith only [hC,hS],by positivity,?_⟩
  intro x
  have hE : Real.exp (-c*‖x‖^2) ≤ Real.exp (-(c/2)*‖x‖^2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hc.le (sq_nonneg ‖x‖)]
  apply max_le
  · rw [Real.norm_of_nonneg (hpos x).le]
    refine ((hTop x).trans (mul_le_mul_of_nonneg_left hE hC.le)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (Real.exp_pos _).le
  · refine (hRat x).trans ?_
    calc
      (D*(1+‖x‖)^k)*p x ≤ (D*(1+‖x‖)^k)*(C*Real.exp (-c*‖x‖^2)) :=
        mul_le_mul_of_nonneg_left (hTop x) (by positivity)
      _ = (D*C)*((1+‖x‖)^k*Real.exp (-c*‖x‖^2)) := by ring
      _ ≤ (D*C)*(B*Real.exp (-(c/2)*‖x‖^2)) :=
        mul_le_mul_of_nonneg_left (hK ‖x‖ (norm_nonneg _)) (by positivity)
      _ ≤ (C+D*C*B)*Real.exp (-(c/2)*‖x‖^2) := by
        have h := mul_nonneg hC.le (Real.exp_nonneg (-(c/2)*‖x‖^2))
        nlinarith only [h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The strongly convex, Lipschitz-score Gibbs reference automatically
has the required upper Gaussian first-jet regularity. -/
theorem normalized_gibbs_bounds_of_strongConvex {W : E → ℝ} {m : ℝ} {L : NNReal}
    (hW : ContDiff ℝ 1 W) (hm : 0 < m)
    (hSC : StrongConvexOn (univ : Set E) m W)
    (hL : LipschitzWith L (fderiv ℝ W))
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E)) :
    ∃ C c D : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ D ∧
      (∀ x, normalizedDensity W x ≤ C*Real.exp (-c*‖x‖^2)) ∧
      (∀ x, ‖fderiv ℝ (normalizedDensity W) x‖ ≤ (D*(1+‖x‖)^1)*normalizedDensity W x) := by
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW.continuous hSC
  have hZ := partition_pos hW.continuous hIW
  let C := Real.exp (-W y + (m/4)*‖y‖^2)/partition W
  have hC : 0 < C := div_pos (Real.exp_pos _) hZ
  let D := ‖fderiv ℝ W 0‖+(L:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C,m/8,D,hC,by positivity,hD,?_,?_⟩
  · intro x
    have hQ := mode_quadratic hSC y hy x
    have hn : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
      have h := norm_add_le (x-y) y
      rwa [sub_add_cancel] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have ha := sq_nonneg (‖x-y‖-‖y‖)
    have hz : ‖x‖^2 ≤ 2*‖x-y‖^2+2*‖y‖^2 := by nlinarith only [hs,ha]
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ m/8 by positivity)
    unfold normalizedDensity C
    rw [div_mul_eq_mul_div,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hZ.le
    apply Real.exp_le_exp.mpr
    nlinarith only [hQ,hh]
  · intro x
    have hEF : normalizedDensity W = fun z => (partition W)⁻¹ * Real.exp (-W z) := by
      funext z
      unfold normalizedDensity
      rw [div_eq_mul_inv,mul_comm]
    have h := (((hW.differentiable_one x).hasFDerivAt.neg).exp.const_mul (partition W)⁻¹).fderiv
    change fderiv ℝ (fun z => (partition W)⁻¹ * Real.exp (-W z)) x =
      (partition W)⁻¹ • (Real.exp (-W x) • -fderiv ℝ W x) at h
    have hd : fderiv ℝ (normalizedDensity W) x =
        (partition W)⁻¹ • (Real.exp (-W x) • -fderiv ℝ W x) := by
      rw [hEF]
      exact h
    rw [hd]
    have he : (partition W)⁻¹ • (Real.exp (-W x) • -fderiv ℝ W x) =
        normalizedDensity W x • -fderiv ℝ W x := by
      unfold normalizedDensity
      rw [smul_smul,div_eq_mul_inv,mul_comm]
    change ‖(partition W)⁻¹ • (Real.exp (-W x) • -fderiv ℝ W x)‖ ≤ _
    rw [he,norm_smul,norm_neg,Real.norm_of_nonneg (density_positive hW.continuous hIW x).le,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (density_positive hW.continuous hIW x).le
    have hLip := hL.dist_le_mul x 0
    rw [dist_eq_norm,dist_zero_right] at hLip
    have hL' := (norm_sub_norm_le (fderiv ℝ W x) (fderiv ℝ W 0)).trans hLip
    dsimp [D]
    rw [pow_one]
    nlinarith only [hL',norm_nonneg x,norm_nonneg (fderiv ℝ W 0),
      show 0 ≤ (L:ℝ) from L.coe_nonneg,
      mul_nonneg (norm_nonneg x) (norm_nonneg (fderiv ℝ W 0))]

theorem normalized_gibbs_jet_of_strongConvex {W : E → ℝ} {m : ℝ} {L : NNReal}
    (hW : ContDiff ℝ 1 W) (hm : 0 < m)
    (hSC : StrongConvexOn (univ : Set E) m W)
    (hL : LipschitzWith L (fderiv ℝ W))
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E)) :
    GaussianJetBound (normalizedDensity W) := by
  obtain ⟨C,c,D,hC,hc,hD,hTop,hRat⟩ := normalized_gibbs_bounds_of_strongConvex hW hm hSC hL hIW
  have hP : ContDiff ℝ 1 (normalizedDensity W) :=
    (Real.contDiff_exp.comp hW.neg).div_const _
  exact gaussian_jet_of_polynomial_ratio hP (density_positive hW.continuous hIW)
    hC hc hD 1 hTop hRat

end
end ColdStartV13.SourceGaussianTails
