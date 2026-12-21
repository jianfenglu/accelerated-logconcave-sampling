import ColdStartV13.VisitRetainedCurvatureContraction
import ColdStartV13.VisitRetainedLikelihoodBridge
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitShiftedDerivativeBudget

/-! Curvature-weighted half of the manuscript’s comparison of
the selected clock position energies, on the literal retained Gaussian law. -/
namespace ColdStartV13.VisitClockCurvatureInput
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitRetainedCurvatureContraction
open ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.RetainedWarmLikelihood (ell retainedLaw)
open scoped ContDiff Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

theorem weighted_momScore_eq (κ : Kernel X X) (A : X→ℝ) (β : ℝ) (M : X → X →L[ℝ] X)
    (q : S) (hL : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A β)) q) :
    M q.1 (momScore (Function.uncurry (relativeJointLog κ A β)) q) =
      weightedScore (κ q.1) (M q.1) β q.2 := by
  rw [momScore_eq_gradient _ _ hL]
  change M q.1 (gradient (fun o => A q.1 + ell (κ q.1) β o) q.2) =
    M q.1 (gradient (ell (κ q.1) β) q.2)
  unfold gradient
  rw [fderiv_const_add]

theorem actual_clock_curvature_input (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v β : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (A : X→ℝ) (M : X → X →L[ℝ] X) :
    let hi := ν ⊗ₘ κhi
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-ouPrecisionClock c v p)*β))
    StronglyMeasurable wh → MemLp wh 2 hi →
    (∀ᵐ p ∂volume.restrict (Icc a (a+1)), ContDiff ℝ 2 (G p) ∧
      StronglyMeasurable (fun z : S => M z.1 (momScore (G p) z))) →
    ∀ᵐ p ∂volume.restrict (Icc a (a+1)),
      let low := retainedLower hi (ouPrecisionClock c v p)
      let wl := fun z : S => M z.1 (momScore (G p) z)
      MemLp wl 2 low ∧ (∫ z, ‖wl z‖^2 ∂low) ≤ ∫ z, ‖wh z‖^2 ∂hi := by
  intro hi wh G hMh hW hLo
  filter_upwards [hLo,ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a (a+1)))]
    with p hp hpI
  have ht := (shifted_ou_time_and_noise hc₀ hc₁ ha hpI hv).1
  have hEq : (fun z : S => M z.1 (momScore (G p) z)) =
      fun z : S => weightedScore (κ z.1) (M z.1) (Real.exp (-ouPrecisionClock c v p)*β) z.2 :=
    funext fun z => weighted_momScore_eq κ A _ M z (hp.1.differentiable (by norm_num) z)
  obtain ⟨hM,hLe⟩ := actual_retained_curvature_score_contraction ν κ κhi ht hβ₀ hβ hHi M hMh
    (hEq ▸ hp.2) hW
  refine ⟨hEq.symm ▸ hM,?_⟩
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) hLe
  exact congrArg (fun d : X => ‖d‖^2) (congrFun hEq z)

end
end ColdStartV13.VisitClockCurvatureInput
