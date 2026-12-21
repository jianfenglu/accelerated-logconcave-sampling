import ColdStartV13.RegSpaceForceCaps
import ColdStartV13.GainHeatForce
import ColdStartV13.RegSpaceJointContinuity

open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce

namespace ColdStartV13.GainAxisIntegratedHessian
open Filter Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.CumulantMajorant ColdStartV13.GaussianConvolution
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.RegSpaceForceCaps
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceJointContinuity
open scoped ContDiff NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Original posterior Taylor bound in normalized spatial units,
retaining its true Hessian instead of losing it in the H=aI bound. -/
theorem normalized_posteriorForce_anisotropic_caps {U : V ι→ℝ} {κ : ℝ} {a : NNReal} {r h : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hh : 0<h) (hr : h≤r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) {n : ℕ} (hn : 0<n) :
    let F := scaledPotential U a
    let f := fun z : V ι=>h⁻¹ • posteriorForce F r (h•z)
    let H := fun w=>observationHessian F r (h•y) (WithLp.toLp 2 w)/(a:ℝ)
    allSplits (coeffTensor (jet f y n)) ((a:ℝ)*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet f y n)) (fun _ w=>Real.sqrt (H w)) ((a:ℝ)*(2:ℝ)^n) := by
  intro F f H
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
    scaled_integrable ha' (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hd.continuous x₀ hmode)
  let b := (a:ℝ)*(2:ℝ)^n*r/r^n
  have hs : allSplits (coeffTensor (jet (posteriorForce F r) (h•y) n)) b :=
    posteriorForce_allSplits F ha hF hCV hLF hZ hr' (h•y) n
  have ht : allTests (coeffTensor (jet (posteriorForce F r) (h•y) n))
      (fun _ w=>Real.sqrt (H w)) b :=
    v13_posteriorForce_allTests hk ha hr' hsc hd hLip x₀ hmode (h•y) hn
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

omit [DecidableEq ι] in
private theorem observationHessian_eq_inner (F : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y w : V ι) :
    observationHessian F r y w=inner ℝ w ((jet (posteriorForce F r) y 1) (fun _=>w)) := by
  let P := smoothedPotential (gibbs F) r
  let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff (gibbs F) hr
  have hP' := ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
  have hE := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y hP').fderiv
  have hh := ColdStartV13.GainHeatForce.gradientJacobian_test P hP y w w
  change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ P) y w at hh
  rw [hE] at hh
  simp only [jet,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,iteratedFDeriv_one_apply]
  exact hh.symm

omit [DecidableEq ι] in
/-- The actual curvature tests are continuous on the original
scalar path even when the physical test vector moves with time. -/
theorem observationHessian_along_continuous (F : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (R : ℝ→ℝ) (Y W : ℝ→V ι) (hR : Continuous R) (hY : Continuous Y)
    (hW : Continuous W) (hR₀ : ∀ t,0<R t) :
    Continuous (fun t=>observationHessian F (R t) (Y t) (W t)) := by
  have h := (posteriorForce_jet_joint_continuousOn F hZ 1).comp_continuous
    (hR.prodMk hY) (fun t=>hR₀ t)
  have hw : Continuous (fun t=> (fun _ : Fin 1=>W t)) := continuous_pi fun _=>hW
  have hh : Continuous (fun t=>jet (posteriorForce F (R t)) (Y t) 1 (fun _=>W t)) :=
    continuous_eval.comp (h.prodMk hw)
  have he (t : ℝ) := observationHessian_eq_inner F hZ (hR₀ t) (Y t) (W t)
  simp_rw [he]
  exact hW.inner hh

end
end ColdStartV13.GainAxisIntegratedHessian

#print axioms ColdStartV13.GainAxisIntegratedHessian.normalized_posteriorForce_anisotropic_caps

#print axioms ColdStartV13.GainAxisIntegratedHessian.observationHessian_along_continuous
