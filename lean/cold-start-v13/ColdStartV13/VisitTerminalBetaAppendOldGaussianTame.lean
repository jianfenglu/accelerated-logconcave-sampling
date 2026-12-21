import ColdStartV13.VisitAmbientGaussianBounds
import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.VisitTerminalBetaAppendOldGaussianTame
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open private pair_bounds from ColdStartV13.VisitAmbientGaussianBounds
noncomputable section

theorem normed_pair_gradient {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (p : X → ℝ) (hp : Differentiable ℝ p)
    (hP : ∀ x, 0 ≤ p x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x) (z : X×E) :
    ‖fderiv ℝ (pairDensity p) z‖ ≤ (C+1)*(1+‖z‖)*pairDensity p z := by
  let L := ContinuousLinearMap.fst ℝ X E
  let R := ContinuousLinearMap.snd ℝ X E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.1‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _)
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _)
  have hd := (((hp z.1).hasFDerivAt.comp z L.hasFDerivAt).mul
    (((stdDensity_contDiff (E:=E)).differentiable (by norm_num) z.2).hasFDerivAt.comp z R.hasFDerivAt)).fderiv
  change fderiv ℝ (pairDensity p) z = p z.1 • ((fderiv ℝ stdDensity z.2).comp R) +
    stdDensity z.2 • ((fderiv ℝ p z.1).comp L) at hd
  have hG := (stdDensity_pos z.2).le
  have h1 : ‖(fderiv ℝ stdDensity z.2).comp R‖ ≤ ‖z.2‖*stdDensity z.2 :=
    ((fderiv ℝ stdDensity z.2).opNorm_comp_le R).trans
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans
      (by simpa using stdDensity_gradient_ratio z.2))
  have h2 : ‖(fderiv ℝ p z.1).comp L‖ ≤ C*(1+‖z.1‖)*p z.1 :=
    ((fderiv ℝ p z.1).opNorm_comp_le L).trans
      ((mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans (by simpa using h z.1))
  have smulBound (a : ℝ) (M : X×E →L[ℝ] ℝ) : ‖a • M‖ ≤ ‖a‖*‖M‖ := by
    apply (a • M).opNorm_le_bound (by positivity)
    intro x
    change ‖a • M x‖ ≤ (‖a‖*‖M‖)*‖x‖
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg _)
  rw [hd]
  refine (norm_add_le (p z.1 • ((fderiv ℝ stdDensity z.2).comp R))
    (stdDensity z.2 • ((fderiv ℝ p z.1).comp L))).trans ?_
  calc
    _ ≤ p z.1 * ‖(fderiv ℝ stdDensity z.2).comp R‖ +
      stdDensity z.2 * ‖(fderiv ℝ p z.1).comp L‖ := by
      exact add_le_add
        (by simpa only [Real.norm_of_nonneg (hP z.1)] using
          smulBound (p z.1) ((fderiv ℝ stdDensity z.2).comp R))
        (by simpa only [Real.norm_of_nonneg hG] using
          smulBound (stdDensity z.2) ((fderiv ℝ p z.1).comp L))
    _ ≤ p z.1*(‖z.2‖*stdDensity z.2) + stdDensity z.2*(C*(1+‖z.1‖)*p z.1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (hP _)) (mul_le_mul_of_nonneg_left h2 hG)
    _ = (‖z.2‖+C*(1+‖z.1‖))*pairDensity p z := by unfold pairDensity; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hP _) hG)
      have hF : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hS : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      nlinarith only [hF,hS,mul_le_mul_of_nonneg_left hF hC]

/-- The actual independent G₀ is adjoined to the native terminal chart with its true
Gaussian density, including a polynomial bound on the complete absolute score. -/
theorem source {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f : X→ℝ) (ht : TameRatio f 1) :
    TameRatio (pairDensity (E:=E) f) 1 := by
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb,hD,hup,hlo,hd⟩ := ht
  have hpos (z : X) : 0≤f z := (by positivity : 0≤L*Real.exp (-b*‖z‖^2)).trans (hlo z)
  obtain ⟨Q,a,P,v,hQ,ha,hP,hv,htop,hmin⟩:=pair_bounds (E:=E) hC₀ hc hL hb hup hlo
  refine ⟨(hC.comp contDiff_fst).mul ((show ContDiff ℝ 1 (stdDensity (E:=E)) from
    stdDensity_contDiff.of_le (by norm_num)).comp contDiff_snd),
    Q,P,a,v,D+1,hQ,hP,ha,hv,by linarith,htop,hmin,?_⟩
  intro z
  simpa only [pow_one] using normed_pair_gradient (E:=E) f hC.differentiable_one hpos hD
    (by simpa only [pow_one] using hd) z

end
end ColdStartV13.VisitTerminalBetaAppendOldGaussianTame
#print axioms ColdStartV13.VisitTerminalBetaAppendOldGaussianTame.source
