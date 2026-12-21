import ColdStartV13.V0808DirectT4ClockPhaseFirst
import ColdStartV13.V0808DirectT4ClockLowerScoreCore

/-! Uniform derivatives of the original unwhitened relative likelihood.
The Gaussian denominator contributes exactly the linear score
innerSL ℝ y, not another moment or a different prior. -/
namespace ColdStartV13.V0808DirectT4ClockCanonicalPhase
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitObservedPhaseDensityEnvelope (observationWhiteEquiv)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical canonical_eq noise whiteLinear_eq whiteLinear)
open ColdStartV13.V0808MixedLowerNativePhaseWindow
  (latentPrior latent_prob floorNoise floor_pos floor_le whitener_bound)
open ColdStartV13.V0808MixedLowerPhaseSpatialGrowth (L smooth)
open ColdStartV13.V0808DirectT4ClockLowerScoreCore (transport)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "P" => Joint X
local notation "Z" => X × X

private theorem std_log_first (z : P) :
    HasFDerivAt (fun y : P=>Real.log (stdDensity y)) (-(innerSL ℝ z)) z := by
  let C : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ P
  have hC : 0<C := by dsimp only [C]; positivity [Real.pi_pos]
  have he : (fun y : P=>Real.log (stdDensity y))=fun y=>Real.log C+(-‖y‖^2/2) := by
    funext y
    unfold stdDensity
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hQ : HasFDerivAt (fun y : P=>-‖y‖^2/2) (-(innerSL ℝ z)) z := by
    convert ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext y; ring
    · ext y
      simp [innerSL_apply_apply]
      ring
  rw [he]
  exact hQ.const_add _

private theorem pre_norm (W : P→L[ℝ]P) :
    ‖((compL ℝ P P ℝ).flip W)‖≤‖W‖ := by
  apply ((compL ℝ P P ℝ).flip W).opNorm_le_bound (norm_nonneg W)
  intro L
  change ‖L.comp W‖≤‖W‖*‖L‖
  simpa only [mul_comm ‖W‖ ‖L‖] using L.opNorm_comp_le W

theorem canonical_score (μ : Measure Z) [IsProbabilityMeasure μ]
    {b ξ p : ℝ} (hb : 0<b) (hξ : 0<ξ) (hp : 10≤p) :
    let ρ := latentPrior μ b ξ p
    let W := whiteLinear (d:=d) b (noise ξ p)⁻¹
    let ℓ := fun y : P=>Real.log (canonical μ b ξ p y)
    let A := ((compL ℝ P P ℝ).flip W)
    fderiv ℝ ℓ = fun y=>A (fderiv ℝ (L ρ) (W y))+innerSL ℝ y := by
  intro ρ W ℓ A
  let : IsProbabilityMeasure ρ := latent_prob μ b ξ p
  have hη : 0<noise ξ p := (floor_pos hξ).trans_le (floor_le hξ hp)
  let U := observationWhiteEquiv (E:=X) hb hη
  have hW : W=U.toContinuousLinearMap := whiteLinear_eq hb hη
  have hD : U.toContinuousLinearMap.det≠0 := by
    change LinearMap.det U.toLinearEquiv.toLinearMap≠0
    simpa only [LinearEquiv.coe_det] using U.toLinearEquiv.det.ne_zero
  have hK := canonical_eq μ hb hη
  change canonical μ b ξ p=fun y=> |U.toContinuousLinearMap.det| *
    HeatEquation.density ρ 1 (U y)/stdDensity y at hK
  let c := Real.log |U.toContinuousLinearMap.det|
  have hEq : ℓ=fun y=>(c+L ρ (W y))-Real.log (stdDensity y) := by
    funext y
    have hd : 0<HeatEquation.density ρ 1 (U y) :=
      (HeatEquation.gaussian_density_contDiff_pos ρ (zero_lt_one : (0:ℝ)<1)).2 _
    change Real.log (canonical μ b ξ p y)=_
    rw [hK,Real.log_div (mul_pos (abs_pos.mpr hD) hd).ne' (stdDensity_pos y).ne',
      Real.log_mul (abs_pos.mpr hD).ne' hd.ne',hW]
    simp only [c,L,ContinuousLinearEquiv.coe_coe]
  rw [hEq]
  funext y
  have hF : HasFDerivAt (fun z : P=>c+L ρ (W z))
      (A (fderiv ℝ (L ρ) (W y))) y :=
    (((smooth ρ).differentiable (by norm_num) (W y)).hasFDerivAt.comp y W.hasFDerivAt).const_add c
  have hStd := std_log_first y
  rw [fderiv_fun_sub hF.differentiableAt hStd.differentiableAt, hF.fderiv, hStd.fderiv,
    sub_neg_eq_add]

private theorem linear_value_growth (T : P→L[ℝ](P→L[ℝ]ℝ))
    (n : ℕ) (hn : 1≤n) (y : P) : ‖T y‖≤‖T‖*(1+‖y‖)^n := by
  have hP : (1:ℝ)≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hy : ‖y‖≤(1+‖y‖)^n := (le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hP hn)
  exact (T.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg T))

set_option synthInstance.maxSize 1024 in
set_option maxSynthPendingDepth 16 in
theorem actual (μ : Measure Z) [IsProbabilityMeasure μ] {b ξ : ℝ}
    (hb : 0<b) (hξ : 0<ξ) :
    ∃ M : ℝ,0≤M ∧ ∃ n : ℕ, ∀ p≥10,
      let g := fderiv ℝ (fun y : P=>Real.log (canonical μ b ξ p y))
      ContDiff ℝ 2 g ∧ ∀ y,
        ‖g y‖≤M*(1+‖y‖)^n ∧ ‖fderiv ℝ g y‖≤M*(1+‖y‖)^n ∧
          ‖fderiv ℝ (fderiv ℝ g) y‖≤M*(1+‖y‖)^n := by
  obtain ⟨C₁,hC₁,n₁,h₁⟩ := V0808DirectT4ClockPhaseFirst.actual μ b hξ
  obtain ⟨⟨C₂,hC₂,n₂,h₂⟩,⟨C₃,hC₃,n₃,h₃⟩⟩ :=
    V0808MixedLowerNativePhaseWindow.actual μ b hξ
  let C := C₁+C₂+C₃
  let n := max 1 (max n₁ (max n₂ n₃))
  let K := |b⁻¹|+(floorNoise ξ)⁻¹
  let B := C*(1+K)^n*(K+K^2+K^3)
  let T : P→L[ℝ](P→L[ℝ]ℝ) := innerSL ℝ
  have hK : 0≤K := add_nonneg (abs_nonneg _) (inv_nonneg.mpr (floor_pos hξ).le)
  have hC : 0≤C := add_nonneg (add_nonneg hC₁ hC₂) hC₃
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B+‖T‖,add_nonneg hB (norm_nonneg _),n,fun p hp=>?_⟩
  let ν := latentPrior μ b ξ p
  let W := whiteLinear (d:=d) b (noise ξ p)⁻¹
  let A := ((compL ℝ P P ℝ).flip W)
  let F := fderiv ℝ (L ν)
  let H := A ∘ F ∘ W
  let : IsProbabilityMeasure ν := latent_prob μ b ξ p
  have hBound (y : P) (j : ℕ) (D : ℝ) (hD : D≤C) (hj : j≤n) :
      D*(1+‖y‖)^j≤C*(1+‖y‖)^n := by
    have hP : (1:ℝ)≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    exact mul_le_mul hD (pow_le_pow_right₀ hP hj) (by positivity) hC
  have hF (y : P) :
      ‖F y‖≤C*(1+‖y‖)^n ∧ ‖fderiv ℝ F y‖≤C*(1+‖y‖)^n ∧
        ‖fderiv ℝ (fderiv ℝ F) y‖≤C*(1+‖y‖)^n := by
    refine ⟨(h₁ ⟨p,hp⟩ y).trans (hBound y n₁ C₁ ?_ ?_),
      (h₂ ⟨p,hp⟩ y).trans (hBound y n₂ C₂ ?_ ?_),
      (h₃ ⟨p,hp⟩ y).trans (hBound y n₃ C₃ ?_ ?_)⟩
    · dsimp only [C]; linarith only [hC₂,hC₃]
    · exact (le_max_left n₁ _).trans (le_max_right 1 _)
    · dsimp only [C]; linarith only [hC₁,hC₃]
    · exact ((le_max_left n₂ n₃).trans (le_max_right n₁ _)).trans (le_max_right 1 _)
    · dsimp only [C]; linarith only [hC₁,hC₂]
    · exact ((le_max_right n₂ n₃).trans (le_max_right n₁ _)).trans (le_max_right 1 _)
  have hW : ‖W‖≤K := whitener_bound b hξ hp
  have hD : fderiv ℝ (⇑W)=Function.const P W := funext (fun _=>W.hasFDerivAt.fderiv)
  have hWG (y : P) :
      ‖W y‖≤K*(1+‖y‖) ∧ ‖fderiv ℝ (⇑W) y‖≤K ∧
        ‖fderiv ℝ (fderiv ℝ (⇑W)) y‖≤K := by
    refine ⟨(W.le_opNorm y).trans (mul_le_mul hW (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) hK),?_⟩
    have hW₂ : fderiv ℝ (fderiv ℝ (⇑W)) y=0 := by
      rw [hD]
      exact fderiv_const_apply W
    rw [W.hasFDerivAt.fderiv,hW₂,norm_zero]
    exact ⟨hW,hK⟩
  have hF2 : ContDiff ℝ 2 F := (smooth ν).fderiv_right (m:=2) (by norm_num)
  obtain ⟨hH,hHG⟩ := transport F W A hF2 W.contDiff n hC hK hF hWG ((pre_norm W).trans hW)
  have he : fderiv ℝ (fun y : P=>Real.log (canonical μ b ξ p y))=fun y=>H y+T y :=
    canonical_score μ hb hξ hp
  rw [he]
  refine ⟨hH.add T.contDiff,fun y=>?_⟩
  have h₁' : fderiv ℝ (fun y=>H y+T y)=fun y=>fderiv ℝ H y+T :=
    funext (fun z=>((hH.differentiable (by norm_num) z).hasFDerivAt.add T.hasFDerivAt).fderiv)
  have h₂' : fderiv ℝ (fderiv ℝ (fun y=>H y+T y)) y=fderiv ℝ (fderiv ℝ H) y := by
    rw [h₁']
    exact (((hH.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt.add_const T).fderiv
  have hTG := linear_value_growth T n (le_max_left 1 _) y
  have hP : (1:ℝ)≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  obtain ⟨h0,h1,h2⟩ := hHG y
  rw [h₂',h₁',add_mul]
  refine ⟨(norm_add_le _ _).trans (add_le_add h0 hTG),
    (norm_add_le _ _).trans (add_le_add h1 (le_mul_of_one_le_right (norm_nonneg T) (one_le_pow₀ hP))),
    h2.trans ?_⟩
  exact le_add_of_nonneg_right (by positivity)

end
end ColdStartV13.V0808DirectT4ClockCanonicalPhase
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockCanonicalPhase.canonical_score
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockCanonicalPhase.actual
