import ColdStartV13.VisitGeneralSelectedBudget
namespace ColdStartV13.VisitGeneralSideBudget
open ColdStartV13.VisitGeneralSelectedScore
open MeasureTheory ProbabilityTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainShape
open ColdStartV13.VisitGeneralGainTail ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitSpectralTailDecay ColdStartV13.VisitSelectedSpectralTransport ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitHardGainSections ColdStartV13.VisitSelectedMomentumQ ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost)
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open private cont_grad from ColdStartV13.VisitActualMatrixAdjoint
open scoped RealInnerProductSpace ContDiff Gradient ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => X →L[ℝ] X
variable [DecidableEq I]

open ColdStartV13.VisitGeneralSelectedBudget (cap cap_bounds)
set_option maxHeartbeats 650000
theorem budget (ν : Measure X) [IsProbabilityMeasure ν] (κ Hi : Kernel X X)
    [IsMarkovKernel κ] [IsMarkovKernel Hi] (A J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    {g dg : ℝ→ℝ} {a v σ η C₀ L : ℝ} (C : Chart g dg a v σ η)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1)
    {Z : ℝ} (hZ : 0≤Z) (hC : 0≤C₀) (hL : 1≤L) (hd : 0<VisitMatrixEntropyEndpoints.dimension I)
    (hdl : log (VisitMatrixEntropyEndpoints.dimension I)≤L) (hvL : v≤100*L+13) (hHi : ∀x,Hi x=retainedLaw (κ x) (g v)) :
    let t := time g v
    let U := relativeJointLog κ A (g v)
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*g v))
    let w := fun p => momScore (G p)
    let μ := ν ⊗ₘ Hi
    let f := fun z : S => upperPositionScore U z.1 z.2
    let B := fun z : S => scoreCost (gradient (fun x => U x z.2)) (chosen w t a χ z.2) z.1
    ContDiff ℝ 2 (Function.uncurry U) → (∀p∈Icc a (a+1),ContDiff ℝ 2 (G p)) →
    StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) → MemLp f 2 μ →
    (∫⁻z,ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ)≤ ENNReal.ofReal Z →
    Integrable B μ ∧ (∫z,B z ∂μ)≤ ((threshold (C₀+8) (L+cap L σ η) (cap L σ η))^2+2)*(∫z,‖f z‖^2 ∂μ)+8*((2:ℝ)^(-4*L)*(1+Z/(2:ℝ)^(L*C₀))) := by
  intro t U G w μ f B hU hG hD h2 h4
  let R := cap L σ η
  have hv : 0≤v := by linarith [C.start,C.gap]
  obtain ⟨hR,hN,hS⟩ := cap_bounds hL C.rate C.positiveNoise hv hvL
  have hX : L≤L+R := by dsimp [R]; linarith
  have hlogR : log R≤L+R := by linarith [Real.log_le_sub_one_of_pos (show 0<R by dsimp [R]; linarith)]
  let δ := (2:ℝ)^(-L*(C₀+8))
  let M := (2:ℝ)^(L*C₀)
  have hMp : 0<M := Real.rpow_pos_of_pos (by norm_num) _
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have hδ₁ : √δ≤1 := by
    refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ)≤2)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hδM : √δ*√M=(2:ℝ)^(-4*L) := by
    dsimp only [δ,M]
    rw [←sqrt_mul (by positivity : 0≤(2:ℝ)^(-L*(C₀+8))),←rpow_add (by norm_num : 0<(2:ℝ)),
      sqrt_eq_rpow,←rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1; ring
  let b := threshold (C₀+8) (L+R) R
  let T := fun z : S => ‖chosen w t a χ z.2 z.1‖
  have hTM : Measurable T := chosen_norm_measurable w t a χ (measurable_const.sub (Real.measurable_log.comp C.measurable)) (fun p=>(hB p).2) hD
  have htail : ∀ᵐ x ∂ν,(∫⁻o in {o | b<T (x,o)},ENNReal.ofReal ((T (x,o))^4) ∂Hi x)≤ENNReal.ofReal δ := by
    apply ae_of_all; intro x
    have he : ∀o,chosen w t a χ o x=operator (κ x) χ g a v o :=
      fun o=>selected_is_operator κ A C χ hχ (fun p=>(hB p).1) x o hG
    dsimp only [T,b]; simp_rw [he]; rw [hHi x]
    refine (negligible (κ x) C hχ hB hd (hL.trans hX) (by linarith : 0≤C₀+8) hR hlogR (hdl.trans hX) hN hS).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    exact mul_le_mul_of_nonneg_right (by linarith : -(L+R)≤ -L) (by linarith)
  have he : f = posScore (Function.uncurry U) := funext fun z =>
    (posScore_eq_gradient _ _ (hU.differentiable (by decide) z)).symm
  have hf : Measurable f := he ▸ (posScore_smooth _ hU).continuous.measurable
  let F := fun z : S => ‖f z-gradient J z.1‖^4
  have hF : Measurable F := ((hf.sub ((cont_grad hJ).measurable.comp measurable_fst)).norm.pow_const 4)
  have h0 : 0 ≤ᵐ[μ] F := ae_of_all _ fun z => by unfold F; positivity
  have hi : Integrable F μ := ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h0).mpr (h4.trans_lt ENNReal.ofReal_lt_top)⟩
  have hMF : (∫ z,F z ∂μ)≤M+Z := by
    have hZ' : (∫ z,F z ∂μ)≤Z := by
      apply (ENNReal.ofReal_le_ofReal_iff hZ).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi h0]; exact h4
    linarith
  have hX' := VisitJointSpectralScore.joint_weighted_spectral_score ν Hi T hTM (fun _=>norm_nonneg _) f hf (gradient J)
    (h2.integrable_norm_pow (p:=2) (by norm_num)) hi hδ (add_pos_of_pos_of_nonneg hMp hZ) hMF htail
  have hz : 0≤Z/M := div_nonneg hZ hMp.le
  have heq : M+Z=M*(1+Z/M) := by field_simp
  have hs : √δ*√(M+Z) ≤ (2:ℝ)^(-4*L)*(1+Z/M) := by
    rw [heq,sqrt_mul hMp.le,←mul_assoc,hδM]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hnn : 0≤1+Z/M := by linarith
    nlinarith only [sq_nonneg (√(1+Z/M)-1),Real.sq_sqrt hnn,hz]
  refine ⟨hX'.1,hX'.2.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _=>sq_nonneg _)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by norm_num)

end
end ColdStartV13.VisitGeneralSideBudget
#print axioms ColdStartV13.VisitGeneralSideBudget.budget
