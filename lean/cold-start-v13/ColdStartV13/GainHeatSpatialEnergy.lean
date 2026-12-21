import ColdStartV13.GainHeatCoordinateJets
import ColdStartV13.GainForceOutputHS
import ColdStartV13.GainHeatHessian
import ColdStartV13.SmoothGibbsCurvature

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology NNReal
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.RelativeDeBruijn ColdStartV13.GainHeatHessian
open ColdStartV13.GainHeatCoordinateJets ColdStartV13.GainForceOutputHS
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.HeatMomentJoint ColdStartV13.FisherSpatialCalculus
open ColdStartV13.CumulantMajorant (energy energy_nonneg)
open ColdStartV13.V13PosteriorForce (observationHessian)

namespace ColdStartV13.GainHeatSpatialEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sqrt_energy_ge {a A E H : ℝ} (ha : 0 < a) (_hA : 0 ≤ A)
    (hE : 0 ≤ E) (hH : 0 ≤ H)
    (h : Real.sqrt a * Real.sqrt E ≤ A * Real.sqrt H) : E ≤ A^2/a*H := by
  have h' := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg E)) h 2
  simp only [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hE,Real.sq_sqrt hH] at h'
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  rwa [mul_comm E a]

set_option maxHeartbeats 1000000 in
/-- Input–space HS energies of the true smoothed-posterior Hessian:
sum every free coordinate except the fixed output test. These are the
n=2 and n=3 tested force tensors needed by the tilted adjoint. -/
theorem v13_tested_hessian_spatial_energies {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (y w : V ι) :
    let F := scaledPotential U a
    let P := smoothedPotential (gibbs F) ρ
    let H := fun i : ι => hessEntry P w (basisDir i)
    (∑ i : ι, ∑ j : ι, (directional (H i) (basisDir j) y)^2) ≤
        (64*a/ρ^2) * observationHessian F ρ y w ∧
    (∑ i : ι, ∑ j : ι, ∑ k : ι,
        (directional (directional (H i) (basisDir j)) (basisDir k) y)^2) ≤
        (2304*a/ρ^4) * observationHessian F ρ y w := by
  intro F P H
  let μ := gibbs F
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let f := meanForce μ F ρ
  let φ := directional P w
  let HH := observationHessian F ρ y w
  let T := fun n (k : Fin n→ι) =>
    iteratedFDeriv ℝ n φ y (fun i => basisDir (k i))
  have hd := hU.differentiable one_ne_zero
  obtain ⟨hPr,hHP,_⟩ := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hρ hρ1 hsc hd hLip x₀ hmode
  let _ : IsProbabilityMeasure μ := hPr
  have hHH : 0 ≤ HH := (show 0 ≤ a/(κ+a)*‖w‖^2 by positivity).trans (hHP y w).1
  have hScale : ContDiff ℝ 1 (fun z : V ι => Real.sqrt a • z) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hGL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a₀
  have hφ : φ = fun z => inner ℝ w (f z) := by
    funext z
    rw [show f z = gradient P z from meanForce_eq_gradient_smoothed hF hGL hZ hρ z,
      real_inner_comm,inner_gradient_left]
    rfl
  have hP : ContDiff ℝ 4 P := by
    have hJ := smoothed_potential_joint_contDiffOn μ 4
    have hCv : ContDiff ℝ 4 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun z : V ι => (ρ,z)) univ (positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hJ.comp hCv.contDiffOn hMap)
  have hφ3 : ContDiff ℝ 3 φ := directional_contDiff (n:=3)
    (by convert hP using 1; norm_num) w
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by norm_num)
  have hBound (n : ℕ) (hn : 0<n) :
      energy (T n) ≤ (((2:ℝ)^n*(n.factorial:ℝ)*a*ρ/ρ^n)^2/a)*HH := by
    have h := v13_actual_tested_force_iterated_hs hk ha hρ hU hsc hLip x₀ hmode y w n hn
    change Real.sqrt a * Real.sqrt (energy (fun k : Fin n→ι =>
      iteratedFDeriv ℝ n (fun z => inner ℝ w (f z)) y (fun i => basisDir (k i)))) ≤ _ at h
    rw [← hφ] at h
    exact sqrt_energy_ge ha (by positivity) (energy_nonneg _) hHH h
  have h2 : (∑ i : ι, ∑ j : ι, (directional (H i) (basisDir j) y)^2) = energy (T 2) := by
    rw [energy_cons 1]
    simp_rw [energy_one]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    congr 1
    change directional (directional φ (basisDir i)) (basisDir j) y = _
    rw [directional₂_eq_jet hφ2]
    unfold T
    congr 1
    funext k
    cases k using Fin.cases <;> simp
  have h3 : (∑ i : ι, ∑ j : ι, ∑ k : ι,
      (directional (directional (H i) (basisDir j)) (basisDir k) y)^2) = energy (T 3) := by
    rw [energy_cons 2]
    simp_rw [energy_cons 1,energy_one]
    let C := fun i j k : ι =>
      (directional (directional (H i) (basisDir j)) (basisDir k) y)^2
    have hreorder : (∑ i : ι, ∑ j : ι, ∑ k : ι, C i j k) =
        ∑ k : ι, ∑ j : ι, ∑ i : ι, C i j k := by
      calc
        _ = ∑ j : ι, ∑ i : ι, ∑ k : ι, C i j k := sum_comm
        _ = ∑ j : ι, ∑ k : ι, ∑ i : ι, C i j k :=
          sum_congr rfl (fun j _ => sum_comm)
        _ = _ := sum_comm
    change (∑ i : ι, ∑ j : ι, ∑ k : ι, C i j k) = _
    rw [hreorder]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    unfold C
    congr 1
    change directional (directional (directional φ (basisDir i)) (basisDir j)) (basisDir k) y = _
    rw [directional₃_eq_jet hφ3]
    unfold T
    congr 1
    funext q
    cases q using Fin.cases with
    | zero => simp
    | succ q => cases q using Fin.cases <;> simp
  constructor
  · rw [h2]
    refine (hBound 2 (by decide)).trans_eq ?_
    norm_num [Nat.factorial]
    field_simp
    ring
  · rw [h3]
    refine (hBound 3 (by decide)).trans_eq ?_
    norm_num [Nat.factorial]
    field_simp
    ring

end
end ColdStartV13.GainHeatSpatialEnergy
