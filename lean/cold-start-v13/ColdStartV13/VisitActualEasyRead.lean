import ColdStartV13.VisitEasyActualGram
import ColdStartV13.VisitHardSourceWindow

namespace ColdStartV13.VisitActualEasyRead
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitLiteralShiftedEasyTerm ColdStartV13.VisitKernelOUScoreMeasurability
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {I : Type*} [Fintype I]
local notation "E" => V I
local notation "Γ" => stdGaussian E
local notation "Ω" => E×(E×E)
local notation "S" => E×E

open ColdStartV13.VisitMixedOperatorCoordinates ColdStartV13.VisitEasyMixedTerm
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos)
open ColdStartV13.GibbsCurvature (gibbs)
open scoped Gradient RealInnerProductSpace
variable {K : Type*} [Fintype K] [DecidableEq I] [DecidableEq K]
local notation "F" => V K

open ColdStartV13.VisitEasyActualGram ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitActualGibbsMixedEasy (physical_actual_projection_derivative)
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitPositionAugmentedHessian
open Set Filter
def easy (L : ℝ→S→ℝ) (N : E→F→L[ℝ]E) (f : ℝ→S→F) (p : ℝ) (z : S) : ℝ :=
  pair (fun k : K×I => (fderiv ℝ (fun y : E => (N y).adjoint (momScore (L p) (y,z.2))) z.1 (std k.2)) k.1)
    (fun k : K×I => fderiv ℝ (fun o => f p (z.1,o)) z.2 (std k.2) k.1)

set_option maxHeartbeats 700000 in
theorem actual_easy_retained (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (J : E→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : E→F→L[ℝ] E) (hN : ContDiff ℝ 1 N) (hN1 : ∀ x, ‖N x‖≤1)
    (L : ℝ→S→ℝ) (uh : S→E) (Fh : S→F) (f : ℝ→S→F) {c a v : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hbv : a+1<v)
    (hu : ProjectedMark ν κ c a v uh (fun p => posScore (L p)))
    (hf : ProjectedMark ν κ c a v Fh f) (W : ℝ)
    (hw : Measurable (fun s : ℝ×S => momScore (L s.1) s.2))
    (hLc : ∀p∈Icc a (a+1), ContDiff ℝ 2 (L p))
    (hMeasy : ∀p∈Icc a (a+1), Measurable (easy L N f p)) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let _μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let t := ouPrecisionClock c v
    let _Z := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
    let M := hNRoot J hJ N
    (∀ᵐ p ∂ζ, let ρ := retainedLower (ν ⊗ₘ κ) (t p)
      let m := fun z : S => M z.1 (momScore (L p) z)
      MemLp m 2 ρ ∧ (∫ z, ‖m z‖^2 ∂ρ)≤W) →
    (∫p, |∫z, easy L N f p z ∂retainedLower (ν ⊗ₘ κ) (t p)| ∂ζ) ≤
      (2*v*Real.sqrt (∫z, ‖uh z‖^2 ∂ν ⊗ₘ κ) + Real.sqrt W)*
      (2*v*Real.sqrt (∫z, ‖Fh z‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ t Z M hW
  let low := fun s : ℝ×Ω => momScore (L s.1) (Z s.1 s.2)
  have hz : Measurable (fun s : ℝ×Ω => (s.1,Z s.1 s.2)) := by
    unfold Z t observedPair clock ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hlM : StronglyMeasurable low := (hw.comp hz).stronglyMeasurable
  obtain ⟨hInt,hPrice⟩ := gram_raw_budget ν κ a c v J hJ hPSD N hN (fun p => momScore (L p)) hw W hW
  let D := fun (s : ℝ×Ω) i => fderiv ℝ N s.2.1 (std i)
  have hd (i : I) : StronglyMeasurable (fun s : ℝ×Ω => D s i) :=
    (((ContinuousLinearMap.apply ℝ (F →L[ℝ] E) (std i)).continuous.comp
      (hN.continuous_fderiv one_ne_zero)).stronglyMeasurable).comp_measurable
        (measurable_fst.comp measurable_snd)
  let G := fun s : ℝ×Ω => ∑ i, inner ℝ ((D s i) ((D s i).adjoint (low s))) (low s)
  have he (B : F →L[ℝ] E) (w : E) : inner ℝ (B (B.adjoint w)) w = ‖B.adjoint w‖^2 := by
    rw [← B.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have hi : Integrable G (ζ.prod μ) := by simpa only [G,D,he] using hInt
  have hp : (∫ s, G s ∂ζ.prod μ) ≤ W := by simpa only [G,D,he] using hPrice
  have hsmall := literal_shifted_easy_gram_term ν κ uh Fh hu.highMeas hf.highMeas hu.highL2 hf.highL2 hc₀ hc₁ ha
    (by linarith : a ≤ a+1) hbv (fun s => N s.2.1)
    (hN.continuous.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_snd))
    (fun s => hN1 s.2.1) D low hd hlM hi
  dsimp only at hsmall
  have hv : 0 ≤ v := by linarith
  have hh := hsmall.trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl _) (Real.sqrt_le_sqrt hp)) (by positivity))
  refine (le_of_eq ?_).trans hh
  apply integral_congr_ae
  have ht : ∀ᵐ p ∂ζ, 0 < t p := (ae_restrict_mem measurableSet_Icc).mono (fun p hp =>
    clock_image_positive hc₀ hc₁ ha (by linarith : a≤a+1) hbv ⟨p,hp,rfl⟩)
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc,hf.fibreCont,hu.condExp,hf.condExp] with p htp hp hfcon huce hfce
  have hl := hLc p hp
  apply congrArg abs
  have hmap := raw_read_map ν κ (t p)
  have eq := integral_map_of_stronglyMeasurable hmap.measurable (μ:=μ) (hMeasy p hp).stronglyMeasurable
  rw [hmap.map_eq] at eq
  refine eq.trans (integral_congr_ae ?_)
  have hCo : ∀ᵐ x ∂ν, Continuous (fun o => posScore (L p) (x,o)) :=
    Filter.Eventually.of_forall (fun x => (posScore_smooth (L p) hl).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hS := physical_actual_projection_derivative ν κ uh (posScore (L p))
    hu.highMeas (hu.highL2.integrable (by norm_num)) htp hCo huce
  have hF := physical_actual_projection_derivative ν κ Fh (f p)
    hf.highMeas (hf.highL2.integrable (by norm_num)) htp hfcon hfce
  filter_upwards [hS,hF] with z hs hfd
  unfold easy
  apply congrArg₂ pair
  · funext k
    rw [VisitShiftedActualScoreJet.actual_shifted_score_product (L p) hl N hN.differentiable_one (Z p z) k]
    change acted _ (fun j i => fderiv ℝ (fun o => posScore (L p) (z.1,o)) (Z p z).2 (std j) i) k +
        differentiated _ (fun j => momScore (L p) (Z p z) j) k = _
    rw [hs]
    rfl
  · funext k
    rw [hfd]
    rfl

end
end ColdStartV13.VisitActualEasyRead
#print axioms ColdStartV13.VisitActualEasyRead.actual_easy_retained

