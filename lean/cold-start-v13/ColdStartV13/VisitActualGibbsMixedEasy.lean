import ColdStartV13.VisitLiteralShiftedEasyPriced
import ColdStartV13.VisitShiftedActualScoreJet
import ColdStartV13.VisitJointDensityMomentum
import ColdStartV13.VisitActualWeightedShiftedWindow

namespace ColdStartV13.VisitActualGibbsMixedEasy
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

/-- A true lower projected smooth field has exactly the raw-tape partial
momentum derivative in the priced shift, with no exceptional observation
depending on the momentum differentiation direction. -/
theorem physical_actual_projection_derivative
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (U l : S → G) (hm : StronglyMeasurable U) (hi : Integrable U (ν ⊗ₘ κ))
    {c v p : ℝ} (ht : 0 < ouPrecisionClock c v p)
    (hcont : ∀ᵐ x ∂ν, Continuous (fun o => l (x,o))) :
    let t := ouPrecisionClock c v p
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let Z := fun z : Ω => (z.1,observedPair t z.2)
    let M := (inferInstance : MeasurableSpace S).comap Z
    (μ[fun q : Ω => U (q.1,q.2.1) | M] =ᵐ[μ] fun q => l (Z q)) →
    ∀ᵐ q ∂μ, fderiv ℝ (fun o => l (q.1,o)) (Z q).2 = physicalMarkDerivative κ U c v (p,q) := by
  intro t μ Z M hCE
  dsimp only [M] at hCE
  clear M
  have h := VisitExactOUProjectionDerivative.physical_projected_derivative_identification
    ν κ (t:=t) ht hm hi hcont hCE
  have he := (integrableFibreMark_spec ν κ U hm hi).2.2.1
  have hFst : MeasurePreserving (Prod.fst : Ω→E) μ ν :=
    ⟨measurable_fst,Measure.fst_compProd ν _⟩
  have ha : ∀ᵐ x ∂ν, ∀ z : E×E, fderiv ℝ (fun o => l (x,o)) (observedPair t z) =
      physicalMarkDerivative κ U c v (p,(x,z)) := by
    filter_upwards [h,he] with x hx heq
    intro z
    unfold physicalMarkDerivative
    rw [heq]
    exact congrFun hx.2 (observedPair t z)
  have hp : ∀ᵐ q ∂μ, ∀ z : E×E, fderiv ℝ (fun o => l (q.1,o)) (observedPair t z) =
      physicalMarkDerivative κ U c v (p,(q.1,z)) := hFst.quasiMeasurePreserving.tendsto_ae ha
  exact hp.mono (fun q hq => hq q.2)

open ColdStartV13.VisitMixedOperatorCoordinates ColdStartV13.VisitEasyMixedTerm
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos)
open ColdStartV13.GibbsCurvature (gibbs)
open scoped Gradient RealInnerProductSpace
variable {K : Type*} [Fintype K] [DecidableEq I] [DecidableEq K]
local notation "F" => V K

set_option maxHeartbeats 650000 in
/-- The actual easy term in Appendix B, conditioned on fixed side information.
The position and test marks are projected as in the manuscript. The momentum
projection, DₓN price and two mixed score derivatives are derived. -/
theorem actual_gibbs_easy_mixed
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (P : E → E → ℝ) (hk : ∀ x, κ x = gibbs (P x)) (hP : ∀ x, Differentiable ℝ (P x))
    (hZ : ∀ x, Integrable (fun y => Real.exp (-(P x y))) volume)
    (hG : ∀ x, MemLp (gradient (P x)) 2 (κ x))
    (N : E → F →L[ℝ] E) (hN : ContDiff ℝ 1 N) (hN1 : ∀ x, ‖N x‖ ≤ 1)
    (J : E → ℝ) (hJ : ∀ x w, 0 ≤ fderiv ℝ (fderiv ℝ J) x w w)
    (CH : E → ℝ) (C : ℝ → E → ℝ) (Fh : S → F) (f : ℝ → S → F)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hbv : a+1<v) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let t := ouPrecisionClock c v
    let Z := fun p (z : Ω) => (z.1, observedPair (t p) z.2)
    let σ := fun p => (inferInstance : MeasurableSpace S).comap (Z p)
    let uh := posScore (fun z : S => CH z.1 + ((1/2:ℝ)*‖z.2‖^2-P z.1 z.2))
    let wh := fun z : S => z.2-gradient (P z.1) z.2
    let L := fun p (q : S) => C p q.1 + ((1/2:ℝ)*‖q.2‖^2 +
      Real.log (HeatEquation.density (κ q.1) (clock (t p)) (Real.exp (t p) • q.2)))
    let H := fun z : S => inner ℝ (wh z) (hNPos J N z.1 (wh z))
    StronglyMeasurable wh → Integrable wh (ν ⊗ₘ κ) →
    (∀ i, MemLp (fun z : S => (fderiv ℝ N z.1 (std i)).adjoint (wh z)) 2 (ν ⊗ₘ κ)) →
    Integrable H (ν ⊗ₘ κ) →
    StronglyMeasurable uh → MemLp uh 2 (ν ⊗ₘ κ) →
    StronglyMeasurable Fh → MemLp Fh 2 (ν ⊗ₘ κ) →
    (∀ᵐ p ∂ζ, ContDiff ℝ 2 (L p)) →
    (∀ᵐ p ∂ζ, ∀ᵐ x ∂ν, Continuous (fun o => f p (x,o))) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => uh (z.1,z.2.1) | σ p] =ᵐ[μ] fun z => posScore (L p) (Z p z)) →
    (∀ᵐ p ∂ζ, μ[fun z : Ω => Fh (z.1,z.2.1) | σ p] =ᵐ[μ] fun z => f p (Z p z)) →
    (∫ p, |∫ z, pair
      (fun k : K×I => (fderiv ℝ (fun y : E => (N y).adjoint (momScore (L p) (y,(Z p z).2)))
        z.1 (std k.2)) k.1)
      (fun k : K×I => fderiv ℝ (fun o => f p (z.1,o)) (Z p z).2 (std k.2) k.1) ∂μ| ∂ζ) ≤
      (2*v*Real.sqrt (∫ z, ‖uh z‖^2 ∂ν ⊗ₘ κ) + Real.sqrt (∫ z, H z ∂ν ⊗ₘ κ)) *
      (2*v*Real.sqrt (∫ z, ‖Fh z‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ t Z σ uh wh L H hwm hwi hNm hHi huM hu hfM hf hL hfc huc hfcE
  obtain ⟨_,low,hlM,hEq,hInt,hPrice⟩ :=
    VisitActualWeightedShiftedWindow.actual_weighted_DxN_window_strong ν κ P hk hP hZ hG N hN J hJ
      hc₀ hc₁ ha hbv hwm hwi hNm hHi
  let D := fun (s : ℝ×Ω) i => fderiv ℝ N s.2.1 (std i)
  have hd (i : I) : StronglyMeasurable (fun s : ℝ×Ω => D s i) :=
    (((ContinuousLinearMap.apply ℝ (F →L[ℝ] E) (std i)).continuous.comp
      (hN.continuous_fderiv one_ne_zero)).stronglyMeasurable).comp_measurable
        (measurable_fst.comp measurable_snd)
  let G := fun s : ℝ×Ω => ∑ i, inner ℝ ((D s i) ((D s i).adjoint (low s))) (low s)
  have he (B : F →L[ℝ] E) (w : E) : inner ℝ (B (B.adjoint w)) w = ‖B.adjoint w‖^2 := by
    rw [← B.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have hi : Integrable G (ζ.prod μ) := by simpa only [G,D,he] using hInt
  have hp : (∫ s, G s ∂ζ.prod μ) ≤ ∫ z, H z ∂ν ⊗ₘ κ := by simpa only [G,D,he] using hPrice
  have hsmall := literal_shifted_easy_gram_term ν κ uh Fh huM hfM hu hf hc₀ hc₁ ha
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
  filter_upwards [ht,hL,hfc,huc,hfcE,hEq] with p htp hl hfcon huce hfce hw
  apply congrArg abs
  apply integral_congr_ae
  have hCo : ∀ᵐ x ∂ν, Continuous (fun o => posScore (L p) (x,o)) :=
    Filter.Eventually.of_forall (fun x => (posScore_smooth (L p) hl).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hS := physical_actual_projection_derivative ν κ uh (posScore (L p))
    huM (hu.integrable (by norm_num)) htp hCo huce
  have hF := physical_actual_projection_derivative ν κ Fh (f p)
    hfM (hf.integrable (by norm_num)) htp hfcon hfce
  filter_upwards [hS,hF] with z hs hfd
  have hm : momScore (L p) (Z p z) = low (p,z) := by
    rw [momScore_eq_gradient _ _ (hl.differentiable (by norm_num) (Z p z))]
    change gradient (fun y => C p z.1 +
      ((1/2:ℝ)*‖y‖^2 + Real.log (HeatEquation.density (κ z.1) (clock (t p)) (Real.exp (t p) • y)))) (Z p z).2 = _
    unfold gradient
    rw [fderiv_const_add]
    exact hw z
  apply congrArg₂ pair
  · funext k
    rw [VisitShiftedActualScoreJet.actual_shifted_score_product (L p) hl N hN.differentiable_one (Z p z) k]
    change acted _ (fun j i => fderiv ℝ (fun o => posScore (L p) (z.1,o)) (Z p z).2 (std j) i) k +
        differentiated _ (fun j => momScore (L p) (Z p z) j) k = _
    rw [hs,hm]
    rfl
  · funext k
    rw [hfd]
    rfl

end
end ColdStartV13.VisitActualGibbsMixedEasy
#print axioms ColdStartV13.VisitActualGibbsMixedEasy.physical_actual_projection_derivative

#print axioms ColdStartV13.VisitActualGibbsMixedEasy.actual_gibbs_easy_mixed
