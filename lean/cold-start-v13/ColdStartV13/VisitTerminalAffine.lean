import ColdStartV13.VisitTerminalCurvature
import ColdStartV13.VisitMomentumCurvatureContraction
import ColdStartV13.SourcePlaneMomentUse

/-! At fixed retained input a row of B−δN has a retained constant and
one linear functional of the spare relative score. Its entire second
moment (including the cross term) contracts under precision projection. -/
namespace ColdStartV13.VisitTerminalAffine
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.OUGradientBudget
open ColdStartV13.VisitMomentumCurvatureContraction ColdStartV13.VisitOUFibreL2
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

theorem affine_contraction (ν : Measure X) [IsProbabilityMeasure ν]
    {c p v : ℝ} (hc : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (hpv : p<v)
    (hK : klDiv ν γ≠∞) (B : ℝ) (u : X) :
    let F := fun j y=>B+spareCovector ν c j y u
    let μ := physicalMomentumLaw ν c
    MemLp (F p) 2 (μ p) ∧
    (∫ y, ‖F p y‖^2 ∂μ p) ≤ ∫ y, ‖F v y‖^2 ∂μ v := by
  intro F μ
  let t := ouPrecisionClock c v p
  let b := absoluteGain c v
  have hb : 0<b := physical_gain_positive hc hc1 (hp.trans hpv.le)
  have hb1 : b^2<1 := by
    have hn : 0<(1:ℝ)/(2*v) := by have := hp.trans hpv.le; positivity
    exact sub_pos.mp (hn.trans_le (physical_noise_lower hc hc1 (hp.trans hpv.le)))
  have ht : 0<t := clock_image_positive hc hc1 hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hgb : exp (-t)*b=absoluteGain c p := by
    rw [clock_gain_matches hc hc1 hp hpv.le, ← actual_gain_ratio hc1 hc hp hpv.le]
    exact div_mul_cancel₀ _ hb.ne'
  have hprob (j : ℝ) : IsProbabilityMeasure (μ j) := by
    rw [show μ j=retainedLaw ν (absoluteGain c j) from physical_law_is_absolute_observation ν c j]
    unfold retainedLaw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let := hprob v
  have hμ : μ p=((μ v).prod γ).map (observedPair t) := by
    rw [show μ p=retainedLaw ν (absoluteGain c p) from physical_law_is_absolute_observation ν c p,
      show μ v=retainedLaw ν b from physical_law_is_absolute_observation ν c v,←hgb]
    exact lower_law_same_ou ν ht hb hb1
  have hLc := actual_spare_covector_memLp ν hc hc1 (hp.trans hpv.le) hK u
  have hL : MemLp (F v) 2 (μ v) := (memLp_const B).add hLc
  have hM : StronglyMeasurable (F v) := by
    change StronglyMeasurable (fun y=>B+fderiv ℝ (ell ν b) y u / _)
    exact (continuous_const.add ((((ell_contDiff ν hb1).fderiv_right (m:=1) (by norm_num)).continuous.clm_apply
      continuous_const).div_const _)).stronglyMeasurable
  have hproj : F p=ouMark (μ v) (F v) t := by
    funext y
    change B+spareCovector ν c p y u=_
    rw [actual_physical_spare_relative_projection ν hc hc1 hp hpv]
    let R := clock t
    have hR : 0<R := by
      change 0<exp (2*t)-1
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    let x := exp t • y
    let post := ColdStartV13.GaussianConvolution.posterior (μ v) (sqrt R) x
    have hpost : IsProbabilityMeasure post :=
      (ColdStartV13.PosteriorMoments.position_memLp (μ v) (sqrt_pos.2 hR) x).1
    have hE : post=ColdStartV13.HeatEquation.posterior (μ v) R x := by
      unfold post ColdStartV13.GaussianConvolution.posterior ColdStartV13.HeatEquation.posterior
      rw [Real.sq_sqrt hR.le]
    have hf : Integrable (fun y=>spareCovector ν c v y u) post := by
      rw [hE]
      exact ColdStartV13.SourcePlaneMomentUse.posterior_integrable_of_prior (μ v) hR x (hLc.integrable (by norm_num))
    change B+(∫ y,spareCovector ν c v y u ∂post)=∫ y,B+spareCovector ν c v y u ∂post
    rw [integral_add (integrable_const _) hf,integral_const];simp
  obtain ⟨hlo,hI⟩ := ou_mark_norm_square (μ v) ht (F v) hM hL
  rw [←hμ,←hproj] at hlo hI
  exact ⟨hlo,hI⟩
end
end ColdStartV13.VisitTerminalAffine
#print axioms ColdStartV13.VisitTerminalAffine.affine_contraction
