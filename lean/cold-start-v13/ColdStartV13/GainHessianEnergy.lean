import ColdStartV13.ForceTestedFrechet
import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.GainActualForwardClock

/-! The genuine physical force's second derivative, dimension-free in
arbitrary directions, via the tested Appell tensor and exact Parseval. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ForceTestedFrechet ColdStartV13.ForceCumulantPullback
open ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.CurvatureBridge
open ColdStartV13.CumulantMajorant (energy)

open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private physicalForce_eq_fderiv_smoothed from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.GainHessianEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup

omit [DecidableEq ι] in
private theorem paired_force_hessian (f : V ι→V ι) (hf : ContDiff ℝ 2 f)
    (y w u v : V ι) :
    fderiv ℝ (fderiv ℝ (fun d => inner ℝ w (f (y+d)))) 0 u v =
      inner ℝ w (fderiv ℝ (fderiv ℝ f) y u v) := by
  let P : V ι→L[ℝ]ℝ := innerSL ℝ w
  let L := (ContinuousLinearMap.compL ℝ (V ι) (V ι) ℝ) P
  have hEq (d : V ι) : fderiv ℝ (fun z => P (f (y+z))) d = L (fderiv ℝ f (y+d)) := by
    have hd := hf.differentiable (by norm_num) (y+d)
    have h' : fderiv ℝ (fun z => P (f z)) (y+d) = L (fderiv ℝ f (y+d)) := by
      exact (P.hasFDerivAt.comp (y+d) hd.hasFDerivAt).fderiv
    exact (fderiv_comp_add_left y).trans h'
  change fderiv ℝ (fderiv ℝ (fun d => P (f (y+d)))) 0 u v = _
  rw [funext hEq]
  have h₁ : fderiv ℝ (fun d => L (fderiv ℝ f (y+d))) 0 =
      fderiv ℝ (fun d => L (fderiv ℝ f d)) y := by
    have h' : fderiv ℝ (fun d => L (fderiv ℝ f (y+d))) 0 =
        fderiv ℝ (fun d => L (fderiv ℝ f d)) (y + 0) := by
      exact fderiv_comp_add_left (𝕜:=ℝ) (f:=fun d : V ι => L (fderiv ℝ f d)) (x:=0) y
    rwa [add_zero] at h'
  have hd := ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
  have h := L.hasFDerivAt.comp y hd
  rw [h₁]
  change (fderiv ℝ (⇑L ∘ fderiv ℝ f) y) u v = _
  rw [h.fderiv]
  rfl

set_option maxHeartbeats 800000 in
/-- Tested physical second derivative in arbitrary directions, with
the dimension-free Appendix A force Hessian weight in true HS norm. -/
theorem v13_force_hessian_tested_hs {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F ρ
    Real.sqrt (∑ i : ι, ∑ j : ι, (inner ℝ w
      (fderiv ℝ (fderiv ℝ f) y (basisDir i) (basisDir j)))^2) ≤
      (8*a/ρ) * (Real.sqrt (ColdStartV13.V13PosteriorForce.observationHessian F ρ y w)/Real.sqrt a) := by
  intro F f
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let μ := gibbs F
  have hd := hU.differentiable one_ne_zero
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hGL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a₀
  have hL : LipschitzWith a₀ (fderiv ℝ F) := ColdStartV13.PosteriorMoments.lipschitz_fderiv_of_gradient hGL
  have hf' : ContDiffOn ℝ 2 (Function.uncurry (meanForce μ F)) (Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hf : ContDiff ℝ 2 f := by
    rw [← contDiffOn_univ]
    have h : ContDiff ℝ 2 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
    have hm : MapsTo (fun z : V ι => (ρ,z)) Set.univ (Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))) :=
      fun _ _ => ⟨hρ,mem_univ _⟩
    have hh := hf'.comp h.contDiffOn hm
    exact hh
  let B := fderiv ℝ (fderiv ℝ (fun d => physicalForce μ ρ F w (y+d))) 0
  have hPhys (d : V ι) : physicalForce μ ρ F w (y+d) = inner ℝ w (f (y+d)) := by
    rw [physicalForce_eq_fderiv_smoothed F hF hL hZ hρ,
      show f (y+d) = gradient (smoothedPotential μ ρ) (y+d) from
        meanForce_eq_gradient_smoothed hF hGL hZ hρ (y+d), ← inner_gradient_left,real_inner_comm]
  have hB (u v : V ι) : B u v = inner ℝ w (fderiv ℝ (fderiv ℝ f) y u v) := by
    dsimp [B]
    rw [funext hPhys]
    exact paired_force_hessian f hf y w u v
  let T := testedPhysicalTensor μ ρ F y w 2
  have hT (i j : ι) : T ![i,j] = B (basisDir i) (basisDir j) := by
    unfold T testedPhysicalTensor
    rw [iteratedFDeriv_two_apply]
    rfl
  have hSum : (∑ i : ι, ∑ j : ι, (B (basisDir i) (basisDir j))^2) = energy T := by
    unfold energy
    have hp : (∑ ij : ι×ι, (B (basisDir ij.1) (basisDir ij.2))^2) = _ :=
      Fintype.sum_prod_type _
    rw [← hp]
    symm
    refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ (fun k => ?_)
    have he : (![k 0,k 1] : Fin 2 → ι) = k := by
      funext i
      fin_cases i <;> rfl
    have ht := hT (k 0) (k 1)
    rw [he] at ht
    exact congrArg (fun z : ℝ => z^2) ht
  let H := ColdStartV13.V13PosteriorForce.observationHessian F ρ y w
  have h := v13_regSpace_all_tested_slots hk (show 0<a₀ from ha) hρ hsc hd hLip x₀ hmode y w
    (n:=2) (by decide) (2:Fin 3)
  have h' := testedRegSpaceTensor_eq_output F (show 0<a₀ from ha) hF hL hZ hρ y w 2 (2:Fin 3)
  have hTn : Real.sqrt (energy T) ≤ (8*a/ρ)*(Real.sqrt H/Real.sqrt a) := by
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    change Real.sqrt a * Real.sqrt (energy (testedRegSpaceTensor F ρ y w 2 2)) ≤ _ at h
    rw [h'] at h
    have hh : Real.sqrt a * Real.sqrt (energy T) ≤ (8*a/ρ)*Real.sqrt H := by
      have haEq : ((a₀:ℝ)) = a := rfl
      simpa only [Nat.factorial, Nat.cast_ofNat,haEq,H,show (2:ℝ)^2=4 by norm_num] using
        (show Real.sqrt a * Real.sqrt (energy T) ≤ _ from h).trans_eq (by
          norm_num [Nat.factorial,H,haEq,F]
          field_simp [hρ.ne']
          simp)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hsqa).mpr
    rw [mul_comm]
    exact hh
  rw [← hSum] at hTn
  simpa only [hB] using hTn



end
end ColdStartV13.GainHessianEnergy
