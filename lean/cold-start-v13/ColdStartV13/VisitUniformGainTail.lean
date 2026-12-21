import ColdStartV13.VisitAmbientGaussianBounds
namespace ColdStartV13.VisitUniformGainTail
open MeasureTheory InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 650000
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
/-- A single Gaussian dominates every normalized gain row, before choosing
the gain schedule. Constants depend on the retained law and the dimensions
only, not on the isometry or its complement. -/
theorem uniform_tail (p : Joint X → ℝ) {C c : ℝ} (hC : 0<C) (hc : 0<c)
    (h : ∀ y,p y ≤ C*Real.exp (-c*‖y‖^2)) :
    ∃ K a : ℝ, 0<K ∧ 0<a ∧ ∀ (Q : X→L[ℝ]E), Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X →
    ∀ z : X×E, pairDensity stdDensity z*(p (WithLp.toLp 2 (z.1,Q.adjoint z.2)) /
      stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))) ≤ K*Real.exp (-a*‖z‖^2) := by
  let s := (Real.sqrt (2*Real.pi))⁻¹
  have hs : 0<s := by dsimp [s]; positivity [Real.pi_pos]
  let N := (s^Module.finrank ℝ X*s^Module.finrank ℝ E)/(s^Module.finrank ℝ (Joint X))
  have hN : 0<N := by dsimp [N]; positivity
  let a := min c (1/2)
  have ha : 0<a := lt_min hc (by norm_num)
  refine ⟨N*C,a,mul_pos hN hC,ha,?_⟩
  intro Q hQ ⟨x,y⟩
  let u : Joint X := WithLp.toLp 2 (x,Q.adjoint y)
  let w := remComp Q hQ y
  have hy : ‖Q.adjoint y‖^2+‖w‖^2=‖y‖^2 := by
    have hh := WithLp.prod_norm_sq_eq_of_L2 (readCompIsometry Q hQ y)
    change _ = ‖Q.adjoint y‖^2+‖w‖^2 at hh
    rw [(readCompIsometry Q hQ).norm_map] at hh
    exact hh.symm
  have hu : ‖u‖^2=‖x‖^2+‖Q.adjoint y‖^2 := WithLp.prod_norm_sq_eq_of_L2 u
  have hsum : ‖u‖^2+‖w‖^2=‖x‖^2+‖y‖^2 := by linarith only [hu,hy]
  have hmax : ‖(x,y)‖^2 ≤ ‖u‖^2+‖w‖^2 := by
    rw [hsum]; change max ‖x‖ ‖y‖ ^2 ≤ _
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h]; linarith only [sq_nonneg ‖x‖]
    · rw [max_eq_left h]; linarith only [sq_nonneg ‖y‖]
  have hex : -c*‖u‖^2-‖w‖^2/2 ≤ -a*‖(x,y)‖^2 := by
    have hu' := mul_le_mul_of_nonneg_right (min_le_left c (1/2)) (sq_nonneg ‖u‖)
    have hw' := mul_le_mul_of_nonneg_right (min_le_right c (1/2)) (sq_nonneg ‖w‖)
    have hx := mul_le_mul_of_nonneg_left hmax ha.le
    dsimp only [a] at hx ⊢; linarith only [hu',hw',hx]
  have he : Real.exp (-‖x‖^2/2)*Real.exp (-‖y‖^2/2) =
      Real.exp (-‖u‖^2/2)*Real.exp (-‖w‖^2/2) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; linarith only [hsum]
  change ((s^Module.finrank ℝ X*Real.exp (-‖x‖^2/2))*(s^Module.finrank ℝ E*Real.exp (-‖y‖^2/2)))*
    (p u/(s^Module.finrank ℝ (Joint X)*Real.exp (-‖u‖^2/2))) ≤ _
  calc
    _ = (s^Module.finrank ℝ X*s^Module.finrank ℝ E)*(Real.exp (-‖x‖^2/2)*Real.exp (-‖y‖^2/2))*
      (p u/(s^Module.finrank ℝ (Joint X)*Real.exp (-‖u‖^2/2))) := by ring
    _ = N*p u*Real.exp (-‖w‖^2/2) := by
      rw [he]; dsimp only [N]; field_simp [(Real.exp_pos (-‖u‖^2/2)).ne',(pow_pos hs (Module.finrank ℝ (Joint X))).ne']
    _ ≤ N*(C*Real.exp (-c*‖u‖^2))*Real.exp (-‖w‖^2/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h u) hN.le) (Real.exp_pos _).le
    _ = (N*C)*Real.exp (-c*‖u‖^2-‖w‖^2/2) := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (mul_pos hN hC).le
end
end ColdStartV13.VisitUniformGainTail
#print axioms ColdStartV13.VisitUniformGainTail.uniform_tail
