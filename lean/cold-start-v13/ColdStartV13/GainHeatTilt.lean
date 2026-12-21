import ColdStartV13.GainHeatForce
import ColdStartV13.WeightedRowBochner
import ColdStartV13.ImplicitRowStarCML

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology Laplacian NNReal
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatForce
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private potential_partial potential_contDiff from ColdStartV13.GaussianSobolev

namespace ColdStartV13.GainHeatTilt

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private local instance : NormedAddCommGroup (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

/-- Negative log of the tilted standard Gaussian, up to an additive
normalizer constant: the Gaussian penalty plus the actual smoothed potential
at the affine observation center. -/
def tiltPotential (P : V ι→ℝ) (x : V ι) (c : ℝ) (z : V ι) : ℝ :=
  ColdStartV13.GaussianSobolev.potential z + P (x+c • z)

def tiltGrad (H : V ι→ℝ) (x : V ι) (c : ℝ) (i : ι) (z : V ι) : ℝ :=
  partialD i (fun w => H (x+c • w)) z

omit [DecidableEq ι] in
private theorem directional_affine (P : V ι→ℝ) (hP : Differentiable ℝ P)
    (x z v : V ι) (c : ℝ) :
    directional (fun w => P (x+c • w)) v z = c*directional P v (x+c • z) := by
  have hI : HasFDerivAt (fun w : V ι => x+c • w)
      (c • ContinuousLinearMap.id ℝ (V ι)) z :=
    ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul c).const_add x
  have h := ((hP (x+c • z)).hasFDerivAt.comp z hI).fderiv
  change (fderiv ℝ (P ∘ (fun w => x+c • w)) z) v = _
  rw [h]
  change (fderiv ℝ P (x+c • z)) (c • v) = _
  simp only [map_smul,smul_eq_mul,directional]

private theorem directional_coordinates
    (P : V ι→ℝ) (y v : V ι) :
    directional P v y = ∑ i : ι, v.ofLp i*directional P (basisDir i) y := by
  unfold directional
  nth_rw 1 [← basisDir_sum v]
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem weighted_hess_divergence (P H : V ι→ℝ)
    (hP : Differentiable ℝ P) (hH : ContDiff ℝ 2 H) (x z : V ι) (c : ℝ) :
    let y := x+c • z
    ColdStartV13.WeightedRowBochner.divergence (tiltPotential P x c) (tiltGrad H x c) z =
      c*directional H z y + c^2 * (∑ i : ι, directional P (basisDir i) y * directional H (basisDir i) y) -
        c^2*(Δ H) y := by
  intro y
  have hHd := hH.differentiable (by norm_num)
  have hAff : ContDiff ℝ 2 (fun w : V ι => x+c • w) := by fun_prop
  have hDi (i : ι) : Differentiable ℝ (directional H (basisDir i)) :=
    (directional_contDiff (n:=1) (by convert hH using 1; norm_num) (basisDir i)).differentiable_one
  have hDc (i : ι) : Differentiable ℝ (fun w => directional H (basisDir i) (x+c • w)) :=
    (hDi i).comp (hAff.differentiable (by norm_num))
  have hU (i : ι) : tiltGrad H x c i = fun w => c*directional H (basisDir i) (x+c • w) :=
    funext fun w => directional_affine H hHd x w (basisDir i) c
  have hD (i : ι) :
      partialD i (tiltGrad H x c i) z =
        c^2*directional (directional H (basisDir i)) (basisDir i) y := by
    rw [hU i]
    change directional (fun w => c*directional H (basisDir i) (x+c • w)) (basisDir i) z = _
    rw [directional_const_mul (hDc i)]
    change c*directional (fun w => directional H (basisDir i) (x+c • w)) (basisDir i) z = _
    rw [directional_affine _ (hDi i)]
    ring
  have hW (i : ι) : partialD i (tiltPotential P x c) z =
      z.ofLp i+c*directional P (basisDir i) y := by
    have hGauss : Differentiable ℝ (ColdStartV13.GaussianSobolev.potential : V ι→ℝ) :=
      potential_contDiff.differentiable (by norm_num)
    have hPc : Differentiable ℝ (fun w => P (x+c • w)) :=
      hP.comp (hAff.differentiable (by norm_num))
    change directional (fun w => ColdStartV13.GaussianSobolev.potential w+P (x+c • w)) (basisDir i) z = _
    rw [directional_add hGauss hPc]
    change directional ColdStartV13.GaussianSobolev.potential (basisDir i) z +
      directional (fun w => P (x+c • w)) (basisDir i) z = _
    rw [directional_affine P hP]
    exact congrArg (fun a => a+c*directional P (basisDir i) y) (potential_partial z i)
  let basis := EuclideanSpace.basisFun ι ℝ
  have hLap := congrFun (laplacian_as_sum basis hH) y
  have hBeq (i : ι) : basis i = basisDir i := EuclideanSpace.basisFun_apply ι ℝ i
  simp only [hBeq] at hLap
  unfold ColdStartV13.WeightedRowBochner.divergence ColdStartV13.WeightedRowBochner.adjoint
  simp_rw [hW,hD,hU]
  rw [directional_coordinates H y z,hLap]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 1400000 in
/-- At positive gain the radius and center transports of the tested
Hessian combine into a weighted Gaussian adjoint and the Hessian-square
reaction. This is pointwise on the actual normalized posterior force. -/
theorem v13_radius_transport_tilted_divergence
    {U : V ι→ℝ} {κ a r t : ℝ} (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (ht : 0 < t) (ht1 : t < 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (x z u v : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*Real.sqrt (1-t^2)
    let c := r*t
    let y := x+c • z
    let P := smoothedPotential μ ρ
    let H := hessEntry P u v
    let Q := meanForce μ F ρ y
    let R := fun b => inner ℝ u (fderiv ℝ (meanForce μ F b) y v)
    (-r*t/Real.sqrt (1-t^2))*deriv R ρ + directional H (r • z+c • (-r • Q)) y =
      ColdStartV13.WeightedRowBochner.divergence (tiltPotential P x c) (tiltGrad H x c) z / t +
      (2*r^2*t)*∑ i : ι, hessEntry P u (basisDir i) y*hessEntry P v (basisDir i) y := by
  intro F μ ρ c y P H Q R
  let basis := EuclideanSpace.basisFun ι ℝ
  have hp : 0 < 1-t^2 := by
    nlinarith [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+t by linarith)]
  have hρ : 0 < ρ := mul_pos hr (Real.sqrt_pos.mpr hp)
  have hR := (v13_forceJacobian_radius_heat basis hk ha hρ hU hsc hLip x₀ hmode y u v).deriv
  have hBeq (i : ι) : basis i = basisDir i := EuclideanSpace.basisFun_apply ι ℝ i
  simp only [hBeq] at hR
  have hk' := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hScale : ContDiff ℝ 1 (fun w : V ι => Real.sqrt a • w) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hQ : Q = gradient P y := meanForce_eq_gradient_smoothed hF hGL hZ hρ y
  have hQi (i : ι) : Q.ofLp i = directional P (basisDir i) y := by
    have hcoord : inner ℝ Q (basisDir i) = Q.ofLp i := by
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← hcoord,hQ,inner_gradient_left]
    rfl
  have hH : ContDiff ℝ 2 H := by
    have hP : ContDiff ℝ 4 P := by
      let T := fun q : ℝ×V ι => smoothedPotential μ q.1 q.2
      have hT := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 4
      have hC : ContDiff ℝ 4 (fun x : V ι => (ρ,x)) := contDiff_const.prodMk contDiff_id
      have hMap : MapsTo (fun x : V ι => (ρ,x)) univ
          (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
      exact contDiffOn_univ.mp (hT.comp hC.contDiffOn hMap)
    unfold H hessEntry
    exact directional_contDiff (n:=2)
      (directional_contDiff (n:=3) (by convert hP using 1; norm_num) u) v
  have hDiv := weighted_hess_divergence P H ((smoothedPotential_contDiff μ hρ).differentiable (by norm_num))
     hH x z c
  have hDir : directional H (r • z+c • (-r • Q)) y =
      r*directional H z y - c*r*∑ i : ι, directional P (basisDir i) y*directional H (basisDir i) y := by
    unfold directional
    simp only [map_add,map_smul,smul_eq_mul]
    change r*directional H z y + c*(-r*directional H Q y) = _
    rw [directional_coordinates H y Q]
    simp_rw [hQi]
    simp only [directional]
    ring
  rw [hDir,hDiv]
  have hR' : deriv R ρ = ρ*((Δ H) y-2*∑ i : ι,
      (directional P (basisDir i) y*directional H (basisDir i) y+
       hessEntry P u (basisDir i) y*hessEntry P v (basisDir i) y)) := hR
  rw [hR',sum_add_distrib]
  dsimp [ρ,c]
  field_simp [ht.ne',(Real.sqrt_pos.mpr hp).ne']
  ring

end
end ColdStartV13.GainHeatTilt
