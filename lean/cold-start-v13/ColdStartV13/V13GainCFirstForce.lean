import ColdStartV13.V13GainCFirstSource
import ColdStartV13.ImplicitRowPhysicalScale
import ColdStartV13.RegSpaceOperatorNorm

/-!
# First derivative tensor of the actual positive-width force readout

The derivative of B=DQ is the real order-two force derivative.
The source normalization a(32r)^2(rρ)/(rρ)^2 gives exactly
2048 ar after multiplying the derivative direction by ρ.
-/
namespace ColdStartV13.V13GainCFirstForce

open ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstSource ColdStartV13.RegSpaceOperatorNorm

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 850000 in
theorem firstCuts_scaled_source_force (Q : V I→V I) (x : V I)
    {a r ρ : ℝ} (ha : 0≤a) (hr : 0<r) (hρ : 0<ρ)
    (hs : allSplits (coeffTensor (jet Q x 2)) (a*(32*r)^2*(r*ρ)/(r*ρ)^2))
    (ht : allTests (coeffTensor (jet Q x 2)) (fun _ v=>Real.sqrt (energy v))
      (a*(32*r)^2*(r*ρ)/(r*ρ)^2)) :
    firstCuts ρ (fderiv ℝ Q) x (2048*a*r) ∧
      ‖fderiv ℝ (fderiv ℝ Q) x‖≤2048*a*r/ρ := by
  have hρ2 : 0≤2*ρ := by positivity
  have hu := scaled_controls hs ht (a:=2*ρ) hρ2
  have h0 : (2*ρ)*(a*(32*r)^2*(r*ρ)/(r*ρ)^2)=2048*a*r := by
    field_simp
    ring
  rw [h0,← coeffTensor_smul] at hu
  have h1 : (2*ρ) • jet Q x 2=ρ • iteratedFDeriv ℝ 2 Q x := by
    rw [jet,smul_smul]
    norm_num [Nat.factorial]
    rw [show 2*ρ*(1/2:ℝ)=ρ by ring]
  rw [h1] at hu
  refine ⟨firstCuts_of_second_force Q ρ x hu.2,?_⟩
  have h := multilinear_norm_le_split (by decide : (0:ℕ)<2) _ (by positivity) hu.1
  rw [norm_smul,Real.norm_of_nonneg hρ.le,← norm_iteratedFDeriv_fderiv (n:=1),
    norm_iteratedFDeriv_one] at h
  exact (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using h)

theorem firstCuts_precomp {F : V I→Endo I} {Y : V I→V I} {x : V I}
    (hF : DifferentiableAt ℝ F (Y x)) (hY : DifferentiableAt ℝ Y x)
    {ρ a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hFcut : firstCuts ρ F (Y x) a) (hYn : ‖fderiv ℝ Y x‖≤b) :
    firstCuts ρ (F ∘ Y) x (a*b) := by
  rw [firstCuts,fderiv_comp x hF hY]
  change twoCuts (jacobianCoeff ((ρ • fderiv ℝ F (Y x)).comp (fderiv ℝ Y x))) _
  rw [jacobianCoeff_preDirection]
  apply twoCuts_preDirection ha hb hFcut
  intro u v
  exact (linearMatrix_splitBound (fderiv ℝ Y x) u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end
end ColdStartV13.V13GainCFirstForce
