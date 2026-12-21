import ColdStartV13.KnotheEuclidean
import ColdStartV13.ShiftedPosteriorTransport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Gaussian first-jet bounds for the actual posterior densities
Translation, a bounded Gaussian likelihood, and normalization preserve
the upper-tail hypothesis for the verified Knothe construction. -/
namespace ColdStartV13.PosteriorGaussianJets

open MeasureTheory InnerProductSpace Set
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.GaussianFiberTails ColdStartV13.ShiftedPosteriorEntropy
open ColdStartV13.ShiftedPosteriorTransport
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gaussian_jet_translate {f : E → ℝ} (hf : GaussianJetBound f) (w : E) :
    GaussianJetBound (fun x => f (x+w)) := by
  obtain ⟨hC,hpos,C,c,hC',hc,hB⟩ := hf
  refine ⟨hC.comp (contDiff_id.add contDiff_const),fun x => hpos _,C*Real.exp (c*‖w‖^2),c/2,
    by positivity,by positivity,?_⟩
  intro x
  have h : fderiv ℝ (fun x => f (x+w)) x = (fderiv ℝ f (x+w)).comp
    (ContinuousLinearMap.id ℝ E) :=
      ((hC.differentiable_one (x+w)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const w)).fderiv
  rw [h,ContinuousLinearMap.comp_id]
  refine (hB (x+w)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC'.le
  apply Real.exp_le_exp.mpr
  have hn : ‖x‖ ≤ ‖x+w‖+‖w‖ := by
    have g := norm_sub_le (x+w) w
    rwa [add_sub_cancel_right] at g
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have ha := sq_nonneg (‖x+w‖-‖w‖)
  have hz : ‖x‖^2 ≤ 2*‖x+w‖^2+2*‖w‖^2 := by nlinarith only [hs,ha]
  have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ c/2 by positivity)
  nlinarith only [hh]

theorem gaussian_jet_mul_controlled {f k : E → ℝ} (hf : GaussianJetBound f)
    (hk : ContDiff ℝ 1 k) (hpos : ∀ x, 0 < k x)
    {D : ℝ} (hD : 0 < D) (hDB : ∀ x, max ‖k x‖ ‖fderiv ℝ k x‖ ≤ D) :
    GaussianJetBound (fun x => f x*k x) := by
  obtain ⟨hC,hfp,C,c,hC',hc,hB⟩ := hf
  refine ⟨hC.mul hk,fun x => mul_pos (hfp _) (hpos _),2*C*D,c,by positivity,hc,?_⟩
  intro x
  have hF := ((hC.differentiable_one x).hasFDerivAt.mul (hk.differentiable_one x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y*k y) x =
    f x • fderiv ℝ k x + k x • fderiv ℝ f x at hF
  rw [hF]
  have h1 := (le_max_left _ _).trans (hB x)
  have h2 := (le_max_right _ _).trans (hB x)
  have hd₁ := (le_max_left _ _).trans (hDB x)
  have hd₂ := (le_max_right _ _).trans (hDB x)
  have hb₁ := mul_le_mul h1 hd₁ (norm_nonneg _) (by positivity)
  have hb₂ := mul_le_mul h1 hd₂ (norm_nonneg _) (by positivity)
  have hb₃ := mul_le_mul hd₁ h2 (norm_nonneg _) hD.le
  apply max_le
  · rw [norm_mul]
    nlinarith only [hb₁,Real.exp_nonneg (-c*‖x‖^2),mul_nonneg hC'.le hD.le,
      mul_nonneg (mul_nonneg hC'.le hD.le) (Real.exp_nonneg (-c*‖x‖^2))]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    nlinarith only [hb₂,hb₃]

theorem gaussian_jet_scale {f : E → ℝ} (hf : GaussianJetBound f) {A : ℝ} (hA : 0 < A) :
    GaussianJetBound (fun x => A*f x) := by
  have hk : GaussianJetBound (fun x => f x*A) :=
    gaussian_jet_mul_controlled hf contDiff_const (fun _ => hA) hA (fun x => by
      rw [(hasFDerivAt_const A x).fderiv,norm_zero,Real.norm_eq_abs,abs_of_pos hA,max_eq_left hA.le])
  simpa only [mul_comm] using hk

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def gaussianLikelihood (v : ℝ) (z x : F) := Real.exp (-quadratic v z x)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem gaussianLikelihood_jet {v : ℝ} (hv : 0 < v) (z : F) :
    ContDiff ℝ 1 (gaussianLikelihood v z) ∧
      (∀ x, 0 < gaussianLikelihood v z x) ∧
      ∀ x, max ‖gaussianLikelihood v z x‖ ‖fderiv ℝ (gaussianLikelihood v z) x‖ ≤
        1+v⁻¹*(1+2*v) := by
  have hq : ContDiff ℝ 1 (quadratic v z) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ))
  refine ⟨Real.contDiff_exp.comp hq.neg,fun x => Real.exp_pos _,?_⟩
  intro x
  have hQ : 0 ≤ quadratic v z x := by unfold quadratic; positivity
  have hExp : gaussianLikelihood v z x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ)
  have h0 : 0 ≤ v⁻¹*(1+2*v) := by positivity
  have hLPos : 0 < gaussianLikelihood v z x := Real.exp_pos _
  apply max_le
  · rw [Real.norm_eq_abs,abs_of_pos hLPos]
    linarith only [hExp,h0]
  · have hDf := ((quadratic_derivative v z x).neg.exp).fderiv
    change fderiv ℝ (gaussianLikelihood v z) x =
      gaussianLikelihood v z x • (-(v⁻¹ • innerSL ℝ (x-z))) at hDf
    rw [hDf,norm_smul,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hLPos,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),innerSL_apply_norm]
    let u := quadratic v z x
    let r := ‖x-z‖
    have heu : u*Real.exp (-u) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (show u ≤ Real.exp u from
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)) (Real.exp_pos (-u)).le
      rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    have hru : r^2 = 2*v*u := by
      unfold r u quadratic
      field_simp [hv.ne']
    have hr : r ≤ 1+r^2 := by nlinarith only [sq_nonneg (r-1/2)]
    have hMul := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-u)).le
    have hOne : Real.exp (-u) ≤ 1 := hExp
    have hsg := mul_le_mul_of_nonneg_left heu (show 0 ≤ 2*v by positivity)
    have hBound : Real.exp (-u)*r ≤ 1+2*v := by
      rw [hru] at hMul
      nlinarith only [hMul,hOne,hsg]
    have hh := mul_le_mul_of_nonneg_left hBound (inv_pos.mpr hv).le
    change Real.exp (-u)*(v⁻¹*r) ≤ _
    nlinarith only [hh]

theorem posterior_jet_bound {U : F → ℝ} (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure F))
    (hJet : GaussianJetBound (normalizedDensity U)) {v : ℝ} (hv : 0 < v) (z : F) :
    GaussianJetBound (normalizedDensity (basePosterior U v z)) := by
  have hA := basePosterior_integrable hU hIU hv z
  have hA' : Continuous (basePosterior U v z) := hU.add (quadratic_continuous v z)
  have hPos := partition_pos hU hIU
  have hPosA := partition_pos hA' hA
  obtain ⟨hL,hLpos,hLb⟩ := gaussianLikelihood_jet hv z
  have hM := gaussian_jet_mul_controlled hJet hL hLpos
    (show 0 < 1+v⁻¹*(1+2*v) by positivity) hLb
  let a := partition U / partition (basePosterior U v z)
  have ha := gaussian_jet_scale hM (show 0 < a from div_pos hPos hPosA)
  convert ha using 1
  funext x
  unfold normalizedDensity gaussianLikelihood a basePosterior
  rw [neg_add,Real.exp_add]
  field_simp [hPos.ne']

theorem shifted_posterior_jet_bound {V : F → ℝ} (hV : Continuous V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure F))
    (hJet : GaussianJetBound (normalizedDensity V)) {v : ℝ} (hv : 0 < v) (z w : F) :
    GaussianJetBound (normalizedDensity (shiftedPosterior V v z w)) := by
  let V' := fun x => V (x+w)
  have hV' : Continuous V' := hV.comp (continuous_id.add continuous_const)
  have hV'I : Integrable (fun x => Real.exp (-V' x)) (volume : Measure F) := hIV.comp_add_right w
  have hE : normalizedDensity V' = fun x => normalizedDensity V (x+w) := by
    have hEq : partition V' = partition V :=
      integral_add_right_eq_self (fun x => Real.exp (-V x)) w
    funext x
    unfold normalizedDensity
    rw [hEq]
  have hVJ : GaussianJetBound (normalizedDensity V') := hE ▸ gaussian_jet_translate hJet w
  exact posterior_jet_bound hV' hV'I hVJ hv z

end
end ColdStartV13.PosteriorGaussianJets
