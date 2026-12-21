import ColdStartV13.VisitObservedPhaseTwoSided
import ColdStartV13.VisitGaussianArrayLikelihood

namespace ColdStartV13.VisitAmbientGaussianBounds
open MeasureTheory InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseTwoSided
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
/-- The ambient Gaussian likelihood product is pointwise a positive
constant times the exact retained density times the orthogonal Gaussian
complement density. No comparison/tail bound on the likelihood is used. -/
theorem ambient_factor (Q : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (p : Joint X → ℝ) :
    ∃ k > (0:ℝ), ∀ z : X×E,
      pairDensity stdDensity z * (p (WithLp.toLp 2 (z.1,Q.adjoint z.2)) /
        stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))) =
      k * pairDensity p (coordinates Q hQ z) := by
  let s := (Real.sqrt (2*Real.pi))⁻¹
  have hs : 0<s := by dsimp [s]; positivity [Real.pi_pos]
  let CX := s ^ Module.finrank ℝ X
  let CE := s ^ Module.finrank ℝ E
  let CJ := s ^ Module.finrank ℝ (Joint X)
  let CC := s ^ Module.finrank ℝ (Complement Q)
  have hpJ : 0 < CJ := by dsimp [CJ]; positivity
  have hpC : 0 < CC := by dsimp [CC]; positivity
  refine ⟨(CX*CE)/(CJ*CC),by dsimp [CX,CE]; positivity,?_⟩
  rintro ⟨x,y⟩
  let u : Joint X := WithLp.toLp 2 (x,Q.adjoint y)
  let w := remComp Q hQ y
  have hy : ‖Q.adjoint y‖^2+‖w‖^2 = ‖y‖^2 := by
    have hh := WithLp.prod_norm_sq_eq_of_L2 (readCompIsometry Q hQ y)
    change _ = ‖Q.adjoint y‖^2+‖w‖^2 at hh
    rw [(readCompIsometry Q hQ).norm_map] at hh
    exact hh.symm
  have hu : ‖u‖^2 = ‖x‖^2+‖Q.adjoint y‖^2 := WithLp.prod_norm_sq_eq_of_L2 u
  have he : -‖x‖^2/2 + -‖y‖^2/2 = -‖u‖^2/2 + -‖w‖^2/2 := by linarith only [hy,hu]
  rw [coordinates_apply Q hQ x y]
  change (CX*Real.exp (-‖x‖^2/2))*(CE*Real.exp (-‖y‖^2/2))*
      (p u/(CJ*Real.exp (-‖u‖^2/2))) =
    (CX*CE/(CJ*CC))*(p u*(CC*Real.exp (-‖w‖^2/2)))
  have hExp : Real.exp (-‖x‖^2/2)*Real.exp (-‖y‖^2/2) =
      Real.exp (-‖u‖^2/2)*Real.exp (-‖w‖^2/2) := by rw [← Real.exp_add,← Real.exp_add,he]
  calc
    _ = (CX*CE)*(Real.exp (-‖x‖^2/2)*Real.exp (-‖y‖^2/2))*
        (p u/(CJ*Real.exp (-‖u‖^2/2))) := by ring
    _ = _ := by
      rw [hExp]
      field_simp [hpJ.ne',hpC.ne',(Real.exp_pos (-‖u‖^2/2)).ne']

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem pair_bounds {p : X → ℝ} {C c L b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hL : 0 < L) (hb : 0 < b)
    (hT : ∀ y, p y ≤ C*Real.exp (-c*‖y‖^2))
    (hLw : ∀ y, L*Real.exp (-b*‖y‖^2) ≤ p y) :
    ∃ C' c' L' b' : ℝ, 0 < C' ∧ 0 < c' ∧ 0 < L' ∧ 0 < b' ∧
      (∀ y : X×E, pairDensity p y ≤ C'*Real.exp (-c'*‖y‖^2)) ∧
      (∀ y : X×E, L'*Real.exp (-b'*‖y‖^2) ≤ pairDensity p y) := by
  let J := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hJ : 0<J := by dsimp [J]; positivity [Real.pi_pos]
  let b' := b+1/2
  let c' := min c (1/2)
  have hc' : 0<c' := lt_min hc (by norm_num)
  refine ⟨C*J,c',L*J,b',mul_pos hC hJ,hc',mul_pos hL hJ,by dsimp [b']; positivity,?_,?_⟩
  · rintro ⟨x,y⟩
    have h : c' * ‖(x,y)‖^2 ≤ c*‖x‖^2+‖y‖^2/2 := by
      change c'*max ‖x‖ ‖y‖ ^ 2 ≤ _
      rcases le_total ‖x‖ ‖y‖ with h|h
      · rw [max_eq_right h]
        have h := mul_le_mul_of_nonneg_right (min_le_right c (1/2)) (sq_nonneg ‖y‖)
        nlinarith only [h,mul_nonneg hc.le (sq_nonneg ‖x‖)]
      · rw [max_eq_left h]
        have h := mul_le_mul_of_nonneg_right (min_le_left c (1/2)) (sq_nonneg ‖x‖)
        nlinarith only [h,sq_nonneg ‖y‖]
    change p x*(J*Real.exp (-‖y‖^2/2)) ≤ _
    calc
      _ ≤ (C*Real.exp (-c*‖x‖^2))*(J*Real.exp (-‖y‖^2/2)) :=
        mul_le_mul_of_nonneg_right (hT x) (by positivity)
      _ = (C*J)*Real.exp (-c*‖x‖^2-‖y‖^2/2) := by rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (by positivity)
  · rintro ⟨x,y⟩
    have hx := pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ ‖(x,y)‖ from le_max_left _ _) 2
    have hy := pow_le_pow_left₀ (norm_nonneg y) (show ‖y‖ ≤ ‖(x,y)‖ from le_max_right _ _) 2
    have h : b*‖x‖^2+‖y‖^2/2 ≤ b'*‖(x,y)‖^2 := by
      calc
        _ ≤ b*‖(x,y)‖^2+‖(x,y)‖^2/2 := add_le_add
          (mul_le_mul_of_nonneg_left hx hb.le) (div_le_div_of_nonneg_right hy (by norm_num))
        _ = _ := by dsimp only [b']; ring
    change _ ≤ p x*(J*Real.exp (-‖y‖^2/2))
    calc
      _ ≤ (L*J)*Real.exp (-b*‖x‖^2-‖y‖^2/2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) (by positivity)
      _ = (L*Real.exp (-b*‖x‖^2))*(J*Real.exp (-‖y‖^2/2)) := by rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hLw x) (by positivity)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
/-- In original ambient coordinates, the actual product-likelihood
density has the Gaussian upper/lower envelope of the observed phase. -/
theorem ambient_two_sided (Q : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (p : Joint X → ℝ) {C c L b : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hL : 0 < L) (hb : 0 < b)
    (hT : ∀ y, p y ≤ C*Real.exp (-c*‖y‖^2))
    (hLw : ∀ y, L*Real.exp (-b*‖y‖^2) ≤ p y) :
    let f := fun z : X×E => pairDensity stdDensity z *
      (p (WithLp.toLp 2 (z.1,Q.adjoint z.2))/stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2)))
    ∃ C' c' L' b' : ℝ, 0 < C' ∧ 0 < c' ∧ 0 < L' ∧ 0 < b' ∧
      (∀ y, f y ≤ C'*Real.exp (-c'*‖y‖^2)) ∧ (∀ y, L'*Real.exp (-b'*‖y‖^2) ≤ f y) := by
  intro f
  obtain ⟨k,hk,hEq⟩ := ambient_factor Q hQ p
  obtain ⟨C₀,c₀,L₀,b₀,hC₀,hc₀,hL₀,hb₀,hT₀,hLw₀⟩ :=
    pair_bounds (E:=Complement Q) hC hc hL hb hT hLw
  simpa only [f,hEq] using two_sided_linear (coordinates Q hQ) (pairDensity p)
    hC₀ hc₀ hL₀ hb₀ hk hT₀ hLw₀

#print axioms ambient_factor
#print axioms ambient_two_sided
end
end ColdStartV13.VisitAmbientGaussianBounds
