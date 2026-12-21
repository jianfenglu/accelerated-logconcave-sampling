import ColdStartV13.VisitActualPolynomialJointAdjoint
import ColdStartV13.VisitAdjointSourceCostMeasurable
import ColdStartV13.VisitAdjointSourceClockMeasurable
import ColdStartV13.VisitActualAdjointRawClockInputs
import ColdStartV13.VisitActualJointAdjointFromClock
import ColdStartV13.VisitActualAugmentedRootGrowth
import ColdStartV13.VisitActualRawPositionAdjoint

namespace ColdStartV13.VisitActualJointAdjointFromClock

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_continuous)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_continuous)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
open ColdStartV13.VisitActualPolynomialJointAdjoint (actual_joint_adjoint_of_polynomial)
open ColdStartV13.VisitAdjointSourceCostMeasurable (source_adjoint_costs_measurable)
open ColdStartV13.VisitAdjointSourceClockMeasurable (source_clock_joint_measurable)
open scoped ContDiff Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

/-- Position-adjoint L² energy on the exact physical joint density, with
every integrated matrix/gradient moment discharged by primitive polynomial
caps. No spectral bound for the score multiplier is assumed here. -/
theorem actual_joint_adjoint_from_clock_all {W : X → ℝ} (hW : ContDiff ℝ 2 W)
    (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) (c a v : ℝ) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (hL : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (L p))
    (q : S → ℝ≥0∞) (hq : Measurable q)
    (A : X → ℝ) (hA : ∀ o, 0 < A o)
    (hDen : ∀ x o, q (x,o) = ENNReal.ofReal (A o * exp (-(W x-ℓ o x))))
    {b C₀ : ℝ} (hb : 0 < b) (hC₀ : 0 ≤ C₀)
    (hGaussian : ∀ᵐ z ∂Measure.prod vol vol,
      q z ≤ ENNReal.ofReal (C₀ * exp (-b*‖z‖^2)))
    [IsFiniteMeasure ((Measure.prod vol vol).withDensity q)]
    (n : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    let w := fun p => momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let H := hessianRoot W hW
    let M := hNRoot W hW N
    let B := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1 +
      scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ o, ContDiff ℝ 2 (T o)) →
    (∀ p, ContDiff ℝ 2 (w p)) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ y : S, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1) →
    StronglyMeasurable (fun z : S => gradient (ℓ z.2) z.1) →
    (∀ z : S, let k := C*(1+‖z‖)^n
      ‖T z.2 z.1‖ ≤ k ∧ ‖H z.1‖ ≤ k ∧ ‖M z.1‖ ≤ k ∧ ‖fderiv ℝ (T z.2) z.1‖ ≤ k ∧
      ‖fderiv ℝ N z.1‖ ≤ k ∧ ‖gradient (ℓ z.2) z.1‖ ≤ k) →
    Measurable (fun z : S => localDiv e (gradient W) (sourceR N (T z.2)) z.1) ∧
    Integrable (fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1) μ ∧
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ e T H M B Δ hT hWS hD1 hD2 hEnv hU hGrowth
  obtain ⟨hT₀,hT₁⟩ := source_clock_joint_measurable w c a v χ hχ hWS hD1 hD2 hEnv
  obtain ⟨hS₀,hC₁,hC₂,hJ,hD,hUm,hΔ⟩ := source_adjoint_costs_measurable W hW ℓ N hN T hT H M
    (hessianRoot_continuous W hW hPSD) (hNRoot_continuous W hW hPSD N (hN.of_le (by decide)))
    hT₀ hT₁ hU
  have huMom := VisitAdjointDensityMoment.pair_density_exponential_moment hb hC₀ q hGaussian
  obtain ⟨_,_,hMi,hJi,_,_⟩ := VisitAdjointCostIntegrability.source_cost_integrability_of_growth μ huMom e
    (fun z => T z.2 z.1) (fun z => H z.1) (fun z => M z.1)
    (fun z => fderiv ℝ (T z.2) z.1) (fun z => fderiv ℝ N z.1) (fun z => gradient (ℓ z.2) z.1)
    n hC hGrowth hS₀ hC₁ hC₂ hJ hD hUm
  refine ⟨hΔ,hMi.add hJi,?_⟩
  exact actual_joint_adjoint_of_polynomial hW hPSD hZ ℓ hℓ hJoint N hN hNop L c a v χ hL
    q hq A hA hDen hb hC₀ hGaussian n hC (ae_of_all _ fun o => ⟨hT o,fun x => hEnv (x,o)⟩)
    hGrowth hS₀ hC₁ hC₂ hJ hD hUm (hΔ.norm.pow_const 2)

end
end ColdStartV13.VisitActualJointAdjointFromClock



namespace ColdStartV13.VisitActualRawPositionAdjoint

open MeasureTheory Finset Real InnerProductSpace ContinuousLinearMap ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv jetCost scoreCost)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitPositionClockMarker (selectedBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported)
open ColdStartV13.VisitActualJointAdjointFromClock (actual_joint_adjoint_from_clock)
open ColdStartV13.VisitActualAdjointRawClockInputs (primitive_score_produces_actual_clock_inputs)
open ColdStartV13.VisitAdjointRootGrowth (root_form_growth augmented_root_polynomial)
open scoped ContDiff Gradient ENNReal RealInnerProductSpace
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X
local notation "vol" => (volume : Measure X)

/-- Exact Appendix B position-adjoint energy inequality. All clock
smoothness, envelope, field growth, canonical root budgets and moment
premises are derived from the unaveraged score and raw coefficient jets.
The ensuing spectral score-multiplier estimate is a separate step. -/
theorem actual_position_adjoint_from_primitive_jets_all {W : X → ℝ}
    (hW : ContDiff ℝ 2 W) (hPSD : ∀ x z, 0 ≤ fderiv ℝ (fderiv ℝ W) x z z)
    (hZ : Integrable (fun x => exp (-W x)) vol)
    (ℓ : X → X → ℝ) (hℓ : ∀ o, ContDiff ℝ 2 (ℓ o))
    (hJoint : ∀ o, Integrable (fun x => exp (-(W x-ℓ o x))) vol)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 2 N) (hNop : ∀ x, ‖N x‖ ≤ 1)
    (L : ℝ → S → ℝ) {c a v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128)
    (ha : 10 ≤ a) (hv : v ∈ Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχm : Measurable χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hL : ∀ p, ContDiff ℝ 2 (L p))
    (q : S → ℝ≥0∞) (hq : Measurable q)
    (A : X → ℝ) (hA : ∀ o, 0 < A o)
    (hDen : ∀ x o, q (x,o) = ENNReal.ofReal (A o * exp (-(W x-ℓ o x))))
    {b C₀ : ℝ} (hb : 0 < b) (hC₀ : 0 ≤ C₀)
    (hGaussian : ∀ᵐ z ∂Measure.prod vol vol, q z ≤ ENNReal.ofReal (C₀ * exp (-b*‖z‖^2)))
    [IsFiniteMeasure ((Measure.prod vol vol).withDensity q)]
    (n : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ C*(1+‖x‖)^n)
    (hN₁ : ∀ x, ‖fderiv ℝ N x‖ ≤ C*(1+‖x‖)^n)
    (hU : StronglyMeasurable (fun z : S => gradient (ℓ z.2) z.1))
    (hUG : ∀ z : S, ‖gradient (ℓ z.2) z.1‖ ≤ C*(1+‖z‖)^n) :
    let w := fun p => momScore (L p)
    let μ := (Measure.prod vol vol).withDensity q
    let e := std (I:=I)
    let T := fun o => selectedBlock w c a v χ o
    let M := hNRoot W hW N
    let B := fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1 +
      scoreCost (gradient (ℓ z.2)) (T z.2) z.1
    let Δ := fun z : S => ‖localDiv e (gradient W) (sourceR N (T z.2)) z.1‖^2
    (∀ p, ContDiff ℝ 3 (w p)) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    StronglyMeasurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ y : S,
      ‖fderiv ℝ (w p) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) y‖ ≤ C*(1+‖y‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) y‖ ≤ C*(1+‖y‖)^n) →
    Measurable (fun z : S => localDiv e (gradient W) (sourceR N (T z.2)) z.1) ∧
    Integrable (fun z : S => hsSq e ((M z.1).comp (T z.2 z.1)) + jetCost e (T z.2) z.1) μ ∧
    Integrable Δ μ ∧ (∫ z, Δ z ∂μ) ≤ 100*(∫ z, B z ∂μ) := by
  intro w μ e T M B Δ hWscore hD1 hD2 hD3 hRaw
  have hC₁ : 0 ≤ C := by linarith
  obtain ⟨hT,hEnv,hTG⟩ := primitive_score_produces_actual_clock_inputs w hc₀ hc₁ ha hv
    χ hχm hχ₀ hχ₁ hWscore hD1 hD2 hD3 n hC₁ hRaw
  let G := (bumpLaw a χ).real univ * (∫ z : X, (1+‖z‖)^n ∂Γ)
  have hG : 0 ≤ G := mul_nonneg measureReal_nonneg (integral_nonneg fun _ => by positivity)
  let d := (Fintype.card I : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let C₂ := 1+C+d*C^2
  have hC₂ : C ≤ C₂ := by dsimp [C₂]; nlinarith [mul_nonneg hd (sq_nonneg C)]
  let C₃ := C₂+C*G
  have hC₃ : C₂ ≤ C₃ := le_add_of_nonneg_right (mul_nonneg hC₁ hG)
  have hC₃' : 1 ≤ C₃ := hC.trans (hC₂.trans hC₃)
  have hNC (x : X) (i : I) : ‖fderiv ℝ N x (std i)‖ ≤ C*(1+‖x‖)^n := by
    have h := (fderiv ℝ N x).le_opNorm (std i)
    rw [(std (I:=I)).orthonormal.norm_eq_one i,mul_one] at h
    exact h.trans (hN₁ x)
  have hM x : ‖M x‖ ≤ C₂*(1+‖x‖)^n :=
    augmented_root_polynomial W hW hPSD N n hC₁ hC₁ hH hNC x
  have hRoot x : ‖hessianRoot W hW x‖ ≤ (1+C)*(1+‖x‖)^n := by
    have h := root_form_growth (I:=I) (K:=K) (hessianRoot W hW x) (fderiv ℝ (fderiv ℝ W) x)
      (fun _ => (0 : V K →L[ℝ] X)) (b:=(1+‖x‖)^n) (CH:=C) (CN:=0)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))) hC₁ le_rfl (hH x)
      (fun _ => by simp) (by
        intro z
        have hh := hessianRoot_inner W hW hPSD x z z
        rw [hessianRoot_adjoint, real_inner_self_eq_norm_sq] at hh
        simpa using hh)
    simpa using h
  have hP (z : S) : (1+‖z.1‖)^n ≤ (1+‖z‖)^n :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right (le_max_left ‖z.1‖ ‖z.2‖) _) _
  have hU₁ : C ≤ C₃ := hC₂.trans hC₃
  have hM₁ : 1+C ≤ C₃ :=
    (show 1+C ≤ C₂ from le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg C))).trans hC₃
  have hTG₁ : C*G ≤ C₃ := le_add_of_nonneg_left (by linarith : 0 ≤ C₂)
  have liftBound (z : S) {a' d' : ℝ} (h₀ : 0 ≤ d') (h₁ : d' ≤ C₃)
      (h₂ : a' ≤ d'*(1+‖z.1‖)^n) : a' ≤ C₃*(1+‖z‖)^n :=
    h₂.trans ((mul_le_mul_of_nonneg_left (hP z) h₀).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  refine VisitActualJointAdjointFromClock.actual_joint_adjoint_from_clock_all hW hPSD hZ ℓ hℓ hJoint N hN hNop L c a v χ hχ₁
    (ae_of_all _ hL) q hq A hA hDen hb hC₀ hGaussian n hC₃' hT
    (fun p => (hWscore p).of_le (by norm_num)) hD1 hD2 hEnv hU ?_
  intro z
  obtain ⟨ht,ht'⟩ := hTG z
  have hl d' (h : d' ≤ C₃) := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1+‖z‖)^n)
  exact ⟨ht.trans (hl _ hTG₁),liftBound z (by linarith) hM₁ (hRoot z.1),
    liftBound z (by linarith : 0 ≤ C₂) hC₃ (hM z.1), ht'.trans (hl _ hTG₁),
    liftBound z hC₁ hU₁ (hN₁ z.1), (hUG z).trans (hl _ hU₁)⟩

end
end ColdStartV13.VisitActualRawPositionAdjoint



#print axioms ColdStartV13.VisitActualJointAdjointFromClock.actual_joint_adjoint_from_clock_all
#print axioms ColdStartV13.VisitActualRawPositionAdjoint.actual_position_adjoint_from_primitive_jets_all

