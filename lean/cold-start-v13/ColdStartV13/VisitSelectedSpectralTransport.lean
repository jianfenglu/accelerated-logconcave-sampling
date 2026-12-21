import ColdStartV13.VisitSelectedMomentumQ
import ColdStartV13.VisitJointSpectralScore
import ColdStartV13.VisitSpectralTailDecay

namespace ColdStartV13.VisitSelectedSpectralTransport
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitSelectedMomentumQ
open ColdStartV13.VisitJointSpectralScore ColdStartV13.VisitSpectralTailDecay
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X →L[ℝ] X)
local notation "Mat" => (EuclideanSpace ℝ (I×I))

omit [DecidableEq I] in
theorem bump_prod_operator_integral (a : ℝ) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχ0 : ∀ p, 0≤χ p) (g : ℝ×X → Mat) :
    (∫ q, toOperator (g q) ∂(bumpLaw a χ).prod Γ) =
      toOperator (∫ q : ℝ×X, χ q.1 • g q ∂(volume.restrict (Icc a (a+1))).prod Γ) := by
  let e : Mat ≃L[ℝ] Op := ContinuousLinearEquiv.equivOfInverse toOperator toCoordinates
    toCoordinates_toOperator toOperator_toCoordinates
  have hE := e.integral_comp_comm (μ:=(bumpLaw a χ).prod Γ) g
  change (∫ q, toOperator (g q) ∂(bumpLaw a χ).prod Γ) = toOperator _ at hE
  rw [hE]
  congr 1
  unfold bumpLaw
  rw [prod_withDensity_left hχ.ennreal_ofReal]
  have hm : Measurable (fun q : ℝ×X => (χ q.1).toNNReal) := (hχ.comp measurable_fst).real_toNNReal
  change (∫ q, g q ∂((volume.restrict (Icc a (a+1))).prod Γ).withDensity
    (fun q => ((χ q.1).toNNReal:ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hm]
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hχ0 _)]

omit [DecidableEq I] in
theorem selected_clock_norm_measurable (w : ℝ → S → X) (c a v : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ p, χ p ≤ 1)
    (hD : StronglyMeasurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2)) :
    Measurable (fun z : S => ‖selectedBlock w c a v χ z.2 z.1‖) := by
  let T := fun q : S × (ℝ × X) => (q.2.1,(q.1.1,lowerMomentum c v q.2.1 q.1.2 q.2.2))
  have hT : Measurable T := by
    unfold T lowerMomentum OUGradientBudget.observedPair VisitMomentumClock.ouPrecisionClock
      OUIntegratedMark.clock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  let B := fun q : S × (ℝ × X) => retainedBlock w c v q.1.2 q.1.1 q.2
  have hB : StronglyMeasurable B :=
    momentumSlot.continuous.comp_stronglyMeasurable (hD.comp_measurable hT)
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ).1
  exact (hB.integral_prod_right' (ν:=(bumpLaw a χ).prod Γ)).norm.measurable

omit [DecidableEq I] in
theorem joint_score_negligible (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (r : S → ℝ) (hr : Measurable r)
    (hr0 : ∀ z, 0 ≤ r z) (u : S → X) (hu : Measurable u) (j : X → X)
    (h2 : Integrable (fun z => ‖u z‖^2) (ν ⊗ₘ κ))
    (h4 : Integrable (fun z => ‖u z-j z.1‖^4) (ν ⊗ₘ κ))
    {b C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hMoment : (∫ z, ‖u z-j z.1‖^4 ∂(ν ⊗ₘ κ)) ≤ (2:ℝ)^(L*C))
    (hTail : ∀ᵐ x ∂ν, (∫⁻ o in {o | b < r (x,o)}, ENNReal.ofReal (r (x,o)^4) ∂κ x) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    Integrable (fun z => r z^2*‖u z‖^2) (ν ⊗ₘ κ) ∧
    (∫ z, r z^2*‖u z‖^2 ∂(ν ⊗ₘ κ)) ≤
      (b^2+2)*(∫ z, ‖u z‖^2 ∂(ν ⊗ₘ κ))+8*(2:ℝ)^(-4*L) := by
  let δ := (2:ℝ)^(-L*(C+8))
  let M := (2:ℝ)^(L*C)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd1 : √δ ≤ 1 := by
    refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
    dsimp [δ]
    refine rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by linarith)
  have hs : √δ*√M = (2:ℝ)^(-4*L) := by
    dsimp [δ,M]
    rw [←sqrt_mul (by positivity : 0 ≤ (2:ℝ)^(-L*(C+8))),←rpow_add (by norm_num : 0 < (2:ℝ)),
      sqrt_eq_rpow,←rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  obtain ⟨hi,h⟩ := joint_weighted_spectral_score ν κ r hr hr0 u hu j h2 h4 hd
    (show 0 < M by unfold M; positivity) hMoment hTail
  refine ⟨hi,h.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => by positivity)
  · rw [mul_assoc,hs]

end
end ColdStartV13.VisitSelectedSpectralTransport
