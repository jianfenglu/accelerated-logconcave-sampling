import ColdStartV13.RegSpaceForceCaps
import ColdStartV13.ImplicitRowPhysicalScale
import ColdStartV13.ImplicitRowLinearSplit
import ColdStartV13.SmoothGibbsCurvature

/-!
# Actual normalized posterior force in the Appendix A H=aI geometry
-/

namespace ColdStartV13.RegSpaceEuclideanCaps

open MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.V13PosteriorForce ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceForceCaps
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Source physical posterior derivative under the isotropic
reference H=aI, then conjugated to the exact normalized units. -/
theorem normalized_posteriorForce_euclidean_caps {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h) (hr : h≤r) (hr1 : r≤1)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) {n : ℕ} (hn : 0<n) :
    let F := scaledPotential U a
    let f := fun z : V ι=>h⁻¹ • posteriorForce F r (h•z)
    allSplits (coeffTensor (jet f y n)) ((a:ℝ)*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet f y n)) (fun _ w=>Real.sqrt (energy w)) ((a:ℝ)*(2:ℝ)^n) := by
  intro F f
  have hr' := hh.trans_le hr
  have ha' : (0:ℝ)<a := ha
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hdF : Differentiable ℝ F :=
    hd.comp (show Differentiable ℝ (fun x : V ι=>Real.sqrt (a:ℝ)•x) by fun_prop)
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_fderiv.mpr ⟨hdF,hLF.continuous⟩
  have hSF : StrongConvexOn Set.univ ((a:ℝ)*κ⁻¹) F :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn ha'.le hsc
  have hCV : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hd.continuous x₀ hmode)
  let b := (a:ℝ)*(2:ℝ)^n*r/r^n
  have hs : allSplits (coeffTensor (jet (posteriorForce F r) (h•y) n)) b :=
    posteriorForce_allSplits F ha hF hCV hLF hZ hr' (h•y) n
  have ht0 := v13_posteriorForce_allTests hk ha hr' hsc hd hLip x₀ hmode (h•y) hn
  have hc := v13_normalized_posterior_curvature hk ha' hr' hr1 hsc hd hLip x₀ hmode
  have ht : allTests (coeffTensor (jet (posteriorForce F r) (h•y) n))
      (fun _ w=>Real.sqrt (energy w)) b := by
    intro s w
    have hb0 : 0≤b := by dsimp [b]; positivity
    refine (ht0 s w).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hb0)
    apply (div_le_iff₀ ha').mpr
    have hb := (hc.2.1 (h•y) (WithLp.toLp 2 w)).2
    change observationHessian F r (h•y) (WithLp.toLp 2 w)≤energy w*(a:ℝ)
    calc
      _ ≤ (a:ℝ)*‖(WithLp.toLp 2 w : V ι)‖^2 := hb
      _ = _ := by
        rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _),mul_comm]
  have hscales := scaled_controls hs ht (a:=h⁻¹*h^n) (by positivity)
  have hf : f=rescale h⁻¹ h (posteriorForce F r) 0 := by
    funext v
    simp [f,rescale]
  rw [hf,jet_rescale _ (posteriorForce_contDiff F ha hF hLF hZ hr'),zero_add,coeffTensor_smul]
  have hc' := normalized_force_scalar_cap ha'.le hh hr hn
  refine ⟨?_,?_⟩
  · intro p hp hpn u v
    exact (hscales.1 p hp hpn u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  · intro s w
    exact (hscales.2 s w).trans (mul_le_mul_of_nonneg_right hc' (Real.sqrt_nonneg _))

end
end ColdStartV13.RegSpaceEuclideanCaps
