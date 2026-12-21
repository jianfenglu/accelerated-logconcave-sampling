import ColdStartV13.ForceTestedFrechet
import ColdStartV13.GainActualForwardClock

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ForceTestedFrechet ColdStartV13.ForceCumulantPullback
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.CumulantMajorant (energy)

open private physicalForce_eq_fderiv_smoothed from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.GainForceOutputHS

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
/-- Actual output-tested Fréchet tensor, at every positive order. Testing
the output first gives a scalar whose true derivative is the Appell
tensor, so no mixed directional or norm comparison is postulated.
The order-three case is the derivative energy of the heat-adjoint field. -/
theorem v13_actual_tested_force_iterated_hs
    {U : V ι→ℝ} {κ a ρ : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι) (n : ℕ) (hn : 0<n) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F ρ
    let T := fun k : Fin n→ι =>
      iteratedFDeriv ℝ n (fun z => inner ℝ w (f z)) y (fun i => basisDir (k i))
    Real.sqrt a*Real.sqrt (energy T) ≤
      ((2:ℝ)^n*(n.factorial:ℝ)*a*ρ/ρ^n) *
        Real.sqrt (ColdStartV13.V13PosteriorForce.observationHessian F ρ y w) := by
  intro F f T
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let μ := gibbs F
  have hd := hU.differentiable one_ne_zero
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hGL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a₀
  have hL : LipschitzWith a₀ (fderiv ℝ F) :=
    ColdStartV13.PosteriorMoments.lipschitz_fderiv_of_gradient hGL
  have hPhys (d : V ι) : physicalForce μ ρ F w (y+d) = inner ℝ w (f (y+d)) := by
    rw [physicalForce_eq_fderiv_smoothed F hF hL hZ hρ,
      show f (y+d) = gradient (smoothedPotential μ ρ) (y+d) from
        meanForce_eq_gradient_smoothed hF hGL hZ hρ (y+d), ← inner_gradient_left,real_inner_comm]
  have hT : testedPhysicalTensor μ ρ F y w n = T := by
    funext k
    unfold testedPhysicalTensor T
    rw [funext hPhys,iteratedFDeriv_comp_add_left (f:=fun z : V ι => inner ℝ w (f z)),add_zero]
  have hB := v13_regSpace_all_tested_slots hk (show 0<a₀ from ha) hρ hsc hd hLip x₀ hmode y w hn
    (Fin.last n)
  change Real.sqrt a * Real.sqrt (energy (testedRegSpaceTensor F ρ y w n (Fin.last n))) ≤ _ at hB
  rw [testedRegSpaceTensor_eq_output F (show 0<a₀ from ha) hF hL hZ hρ,hT] at hB
  exact hB

end
end ColdStartV13.GainForceOutputHS
