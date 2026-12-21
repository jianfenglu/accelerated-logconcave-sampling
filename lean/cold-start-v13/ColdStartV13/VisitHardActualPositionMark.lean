import ColdStartV13.VisitHardSourceWindow
import ColdStartV13.VisitSelectedDensitySpectralPrice
import ColdStartV13.VisitActualPhysicalClockPrice
import ColdStartV13.VisitExactOUProjectionDerivative

namespace ColdStartV13.VisitHardActualPositionMark
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRetainedPositionScore ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitClockPositionInput (relative_joint_likelihood_tilt)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitSelectedDensitySpectralPrice (upper_score_L2_from_density)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitActualUpperDensityInputs (actual_upper_density_inputs)
open ColdStartV13.VisitExactOUProjectionDerivative (retained_physical_ou_condExp)
open scoped Gradient MeasureTheory ProbabilityTheory ENNReal
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

set_option maxHeartbeats 330000 in
/-- The upper position mark is the derivative of the *same* Gaussian
likelihood. Its L² moment and its true lower conditional projection are
deduced from the stated joint density tail. -/
theorem actual_position_mark (ν : Measure X) [IsProbabilityMeasure ν]
    (K₀ κ : Kernel X X) [IsMarkovKernel K₀] [IsMarkovKernel κ] (A : X→ℝ)
    {c a v β : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hb₀ : 0<β) (hb : β^2<1) (hHi : ∀ x, κ x = retainedLaw (K₀ x) β)
    (R : X→ℝ) (hR : Continuous R) (hRpos : ∀x, 0 < R x)
    (q : S→ℝ≥0∞) (hμ : ν ⊗ₘ κ = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hpos : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ z ∂(volume : Measure X).prod volume, q z≤ENNReal.ofReal (C*exp (-b*‖z‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D) :
    let t := ouPrecisionClock c v
    let U := relativeJointLog K₀ A β
    let F := fun z : S => upperPositionScore U z.1 z.2
    let G := fun p => Function.uncurry (relativeJointLog K₀ A (exp (-t p)*β))
    let g := fun p => posScore (G p)
    (∀ z, q z=ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) → (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖≤D*(1+‖z‖)^n) →
    (∀p∈Icc a (a+1), ContDiff ℝ 2 (G p)) →
    Measurable (fun s : ℝ×S => ‖g s.1 s.2‖^2) →
    Measurable (fun s : ℝ×S => jac (fun o => g s.1 (s.2.1,o)) s.2.2) →
    ProjectedMark ν κ c a v F g := by
  intro t U F G g hden hU hscore hG hM hJ
  have hF : MemLp F 2 (ν ⊗ₘ κ) := upper_score_L2_from_density (ν ⊗ₘ κ) U hU q hμ hpos hC hTail n D hscore
  have hFid : F = posScore (Function.uncurry U) := funext fun z =>
    (posScore_eq_gradient _ _ (hU.differentiable (by decide) z)).symm
  have hFm : StronglyMeasurable F := hFid ▸ (posScore_smooth _ hU).continuous.stronglyMeasurable
  have hEnv := (actual_upper_density_inputs U hU R hR hRpos q hden hpos hC hTail n hD hscore).2
  have hℓ : ∀ᵐ o ∂Γ, Differentiable ℝ (fun x => U x o) := ae_of_all _ fun o =>
    (hU.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const o))
  have hId (p : ℝ) (hp : p∈Icc a (a+1)) (x o : X) :
      g p (x,o) = OUIntegratedMark.ouMark (κ x) (fun y => F (x,y)) (t p) o := by
    have ht := (shifted_ou_time_and_noise hc hc' ha hp hv).1
    rw [show g p (x,o) = gradient (fun x' => G p (x',o)) x from
      posScore_eq_gradient _ _ ((hG p hp).differentiable (by decide) (x,o))]
    have hfun : (fun x' => G p (x',o)) = fun x' =>
      lowerLog Γ U (t p) o x' - gaussianObservationOffset (t p) o := funext fun x' =>
        (tied_likelihood_lower_log K₀ A ht hb₀ hb x' o).symm
    rw [hfun,hHi,(relative_joint_likelihood_tilt K₀ A hb x).2]
    calc
      _ = gradient (lowerLog Γ U (t p) o) x := by unfold gradient; rw [fderiv_sub_const]
      _ = _ := position_score_mark_exact Γ U ht o x hℓ (relative_joint_likelihood_tilt K₀ A hb x).1
        (hEnv _ ht x o)
  refine ⟨hFm,hF,hM,hJ,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=a+1))] with p hp
    exact ae_of_all _ fun x => (posScore_smooth _ (hG p hp)).continuous.comp (continuous_const.prodMk continuous_id)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=a+1))] with p hp
    have ht := (shifted_ou_time_and_noise hc hc' ha hp hv).1
    exact (retained_physical_ou_condExp ν κ ht hFm (hF.integrable (by norm_num))).trans
      (ae_of_all _ fun z => (hId p hp z.1 _).symm)

end
end ColdStartV13.VisitHardActualPositionMark
#print axioms ColdStartV13.VisitHardActualPositionMark.actual_position_mark
