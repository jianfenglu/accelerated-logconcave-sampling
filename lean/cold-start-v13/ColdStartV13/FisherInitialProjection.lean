import ColdStartV13.HeatPosteriorScoreMean
import ColdStartV13.HeatPosteriorJointMoments

/-!
# The initial relative score and the two real posterior error terms

For a pair of C¹,¹ Gibbs priors, the positive-time score difference
is the projected original score difference plus two small errors.
An exact one-coordinate conditional second-moment inequality separates
these terms without losing the limiting unit coefficient on the
original Fisher information.
-/

namespace ColdStartV13.FisherInitialProjection

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.HeatEquation ColdStartV13.GibbsCurvature
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.FisherHeatTime
open scoped NNReal Topology ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "posterior_X_checked%" : term => do
  let mod := `ColdStartV13.HeatTail
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `posterior_moments))

open Lean Elab Term Meta in
local elab "lipschitzLp_checked%" : term => do
  let mod := `ColdStartV13.PosteriorMoments
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `lipschitz_memLp_of_id))

def inputScoreDiff (U V : E → ℝ) (e x : E) : ℝ :=
  fderiv ℝ V x e - fderiv ℝ U x e

def scoreFluctuation (V : E → ℝ) (y e x : E) : ℝ :=
  (fderiv ℝ V x-fderiv ℝ V y) e

theorem relativeScore_decompose {U V : E → ℝ} {A B : ℝ≥0}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) (y e : E) :
    let P := posterior (gibbs U) t y
    let Q := posterior (gibbs V) t y
    scoreDifference (gibbs U) (gibbs V) t y e =
      (∫ x, inputScoreDiff U V e x ∂P) +
      (∫ x, scoreFluctuation V y e x ∂Q) -
      (∫ x, scoreFluctuation V y e x ∂P) := by
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let P := posterior p t y
  let Q := posterior q t y
  obtain ⟨hP,hXP,_⟩ := (posterior_X_checked%) p ht y
  obtain ⟨hQ,hXQ,_⟩ := (posterior_X_checked%) q ht y
  have huP : Integrable (fun x => fderiv ℝ U x e) P := by
    have h : MemLp (fderiv ℝ U) 2 P := (lipschitzLp_checked%) hAU hXP
    exact ((ContinuousLinearMap.apply ℝ ℝ e).integrable_comp (h.integrable (by norm_num)))
  have hvP : Integrable (fun x => fderiv ℝ V x e) P := by
    have h : MemLp (fderiv ℝ V) 2 P := (lipschitzLp_checked%) hBV hXP
    exact ((ContinuousLinearMap.apply ℝ ℝ e).integrable_comp (h.integrable (by norm_num)))
  have hvQ : Integrable (fun x => fderiv ℝ V x e) Q := by
    have h : MemLp (fderiv ℝ V) 2 Q := (lipschitzLp_checked%) hBV hXQ
    exact ((ContinuousLinearMap.apply ℝ ℝ e).integrable_comp (h.integrable (by norm_num)))
  unfold scoreDifference
  rw [gaussian_logScore_eq_posterior_mean hU hAU hIU ht,
    gaussian_logScore_eq_posterior_mean hV hBV hIV ht,integral_neg,integral_neg]
  change -(∫ x, fderiv ℝ U x e ∂P) - -(∫ x, fderiv ℝ V x e ∂Q) = _
  unfold inputScoreDiff scoreFluctuation
  simp only [sub_apply]
  rw [integral_sub hvP huP,integral_sub hvQ (integrable_const _),integral_sub hvP (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem square_mean_le {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}
    (hf : MemLp f 2 P) : (∫ x, f x ∂P)^2 ≤ ∫ x, f x^2 ∂P := by
  have h := variance_nonneg f P
  rw [variance_eq_sub hf] at h
  exact sub_nonneg.mp h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem scoreFluctuation_square_mean_le {V : E → ℝ} {B : ℝ≥0}
    (hBV : LipschitzWith B (fderiv ℝ V)) {P : Measure E} [IsProbabilityMeasure P]
    (hXP : MemLp (id : E → E) 2 P) (y e : E) :
    (∫ x, scoreFluctuation V y e x ∂P)^2 ≤
      ((B:ℝ)^2*‖e‖^2)*(∫ x, ‖x-y‖^2 ∂P) := by
  have hDf : MemLp (fderiv ℝ V) 2 P := (lipschitzLp_checked%) hBV hXP
  have hL : MemLp (fun x => fderiv ℝ V x-fderiv ℝ V y) 2 P := hDf.sub (memLp_const _)
  have hm : MemLp (scoreFluctuation V y e) 2 P :=
    hL.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ e)
  have hZ : MemLp (fun x => x-y) 2 P := hXP.sub (memLp_const y)
  have hX : Integrable (fun x => ‖x-y‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ
  have hn (x : E) : |scoreFluctuation V y e x| ≤ (B:ℝ)*‖x-y‖*‖e‖ := by
    exact (show ‖(fderiv ℝ V x-fderiv ℝ V y) e‖ ≤ _
      from ((fderiv ℝ V x-fderiv ℝ V y).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right (hBV.norm_sub_le x y) (norm_nonneg _)))
  refine (square_mean_le hm).trans ?_
  rw [← integral_const_mul]
  refine integral_mono hm.integrable_sq (hX.const_mul _) fun x => ?_
  exact ((pow_le_pow_left₀ (abs_nonneg _) (hn x) 2).trans_eq
    (by ring : ((B:ℝ)*‖x-y‖*‖e‖)^2 = _)).trans_eq' (sq_abs _)

theorem relativeScore_square_le_initial_projection {U V : E → ℝ} {A B : ℝ≥0}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) (y e : E) :
    let P := posterior (gibbs U) t y
    let Q := posterior (gibbs V) t y
    scoreDifference (gibbs U) (gibbs V) t y e^2 ≤
      (1+δ)*(∫ x, inputScoreDiff U V e x^2 ∂P) +
      (2*(1+δ⁻¹)*(B:ℝ)^2*‖e‖^2)*((∫ x, ‖x-y‖^2 ∂P)+(∫ x, ‖x-y‖^2 ∂Q)) := by
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let P := posterior p t y
  let Q := posterior q t y
  obtain ⟨hP,hXP,_⟩ := (posterior_X_checked%) p ht y
  obtain ⟨hQ,hXQ,_⟩ := (posterior_X_checked%) q ht y
  let a := ∫ x, inputScoreDiff U V e x ∂P
  let b := ∫ x, scoreFluctuation V y e x ∂Q
  let c := ∫ x, scoreFluctuation V y e x ∂P
  have hs := relativeScore_decompose hU hV hAU hBV hIU hIV ht y e
  change scoreDifference p q t y e = a+b-c at hs
  have ha₀ : MemLp (inputScoreDiff U V e) 2 P := by
    have hDU : MemLp (fderiv ℝ U) 2 P := (lipschitzLp_checked%) hAU hXP
    have hDV : MemLp (fderiv ℝ V) 2 P := (lipschitzLp_checked%) hBV hXP
    exact (hDV.sub hDU).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ e)
  have ha : a^2 ≤ ∫ x, inputScoreDiff U V e x^2 ∂P := square_mean_le ha₀
  have hb : b^2 ≤ ((B:ℝ)^2*‖e‖^2)*(∫ x, ‖x-y‖^2 ∂Q) :=
    scoreFluctuation_square_mean_le hBV hXQ y e
  have hc : c^2 ≤ ((B:ℝ)^2*‖e‖^2)*(∫ x, ‖x-y‖^2 ∂P) :=
    scoreFluctuation_square_mean_le hBV hXP y e
  have hcross : (a+b-c)^2 ≤ (1+δ)*a^2+(1+δ⁻¹)*(b-c)^2 := by
    have hh := div_nonneg (sq_nonneg (δ*a-(b-c))) hδ.le
    have he : (δ*a-(b-c))^2/δ = δ*a^2+δ⁻¹*(b-c)^2-2*a*(b-c) := by
      field_simp [hδ.ne']
      ring
    rw [he] at hh
    nlinarith only [hh]
  have herr : (b-c)^2 ≤ 2*(b^2+c^2) := by nlinarith only [sq_nonneg (b+c)]
  change scoreDifference p q t y e^2 ≤ _
  rw [hs]
  refine hcross.trans ?_
  have hB : 0 ≤ (1+δ⁻¹) := by positivity
  have he := mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_left
    (add_le_add hb hc) (by norm_num))) hB
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) he).trans_eq (by ring)

end
end ColdStartV13.FisherInitialProjection
