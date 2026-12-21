import ColdStartV13.GainHeatTilt
import ColdStartV13.CurvatureBridge
import ColdStartV13.GainFieldLipschitz

open Set Filter MeasureTheory Finset InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainHeatTilt ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus
open ColdStartV13.CurvatureBridge
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private potential_contDiff potential_partial partial_coord from ColdStartV13.GaussianSobolev
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz

namespace ColdStartV13.GainHeatTiltCoordinates

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem directional_affine_local (P : V ι→ℝ) (hP : Differentiable ℝ P)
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

theorem tiltGrad_affine {H : V ι→ℝ} (hH : Differentiable ℝ H)
    (x z : V ι) (c : ℝ) (i : ι) :
    tiltGrad H x c i z = c * directional H (basisDir i) (x+c • z) :=
  directional_affine_local H hH x z (basisDir i) c

theorem tiltGrad_deriv_affine {H : V ι→ℝ} (hH : ContDiff ℝ 2 H)
    (x z : V ι) (c : ℝ) (i j : ι) :
    partialD j (tiltGrad H x c i) z =
      c^2 * directional (directional H (basisDir i)) (basisDir j) (x+c • z) := by
  rw [show tiltGrad H x c i = fun w => c*directional H (basisDir i) (x+c • w) from
    funext fun w => tiltGrad_affine (hH.differentiable (by norm_num)) x w c i]
  have hD : Differentiable ℝ (directional H (basisDir i)) :=
    (directional_contDiff (n:=1) (by convert hH using 1; norm_num) (basisDir i)).differentiable_one
  have hAff : Differentiable ℝ (fun w : V ι => x+c • w) := by fun_prop
  change directional (fun w => c * directional H (basisDir i) (x+c • w)) (basisDir j) z = _
  have hC : Differentiable ℝ (fun w => directional H (basisDir i) (x+c • w)) := hD.comp hAff
  rw [directional_const_mul hC]
  change c * directional (fun w => directional H (basisDir i) (x+c • w)) (basisDir j) z = _
  rw [directional_affine_local _ hD]
  ring

theorem tiltPotential_score {P : V ι→ℝ} (hP : Differentiable ℝ P) (x z : V ι) (c : ℝ) (i : ι) :
    partialD i (tiltPotential P x c) z = z.ofLp i + c*directional P (basisDir i) (x+c • z) := by
  have hGauss : Differentiable ℝ (ColdStartV13.GaussianSobolev.potential : V ι→ℝ) :=
    potential_contDiff.differentiable (by norm_num)
  have hAff : Differentiable ℝ (fun w : V ι => x+c • w) := by fun_prop
  change directional (fun w => ColdStartV13.GaussianSobolev.potential w+P (x+c • w)) (basisDir i) z = _
  have hPc : Differentiable ℝ (fun w => P (x+c • w)) := hP.comp hAff
  rw [directional_add hGauss hPc]
  change directional ColdStartV13.GaussianSobolev.potential (basisDir i) z +
    directional (fun w => P (x+c • w)) (basisDir i) z = _
  rw [directional_affine_local P hP]
  exact congrArg (fun a => a+c*directional P (basisDir i) (x+c • z)) (potential_partial z i)

theorem tiltPotential_hessian {P : V ι→ℝ} (hP : ContDiff ℝ 2 P) (x z : V ι) (c : ℝ) (i j : ι) :
    partialD i (partialD j (tiltPotential P x c)) z =
      (if j=i then 1 else 0) + c^2 * fderiv ℝ (fderiv ℝ P) (x+c • z) (basisDir i) (basisDir j) := by
  have hs : partialD j (tiltPotential P x c) =
      fun w => w.ofLp j + c*directional P (basisDir j) (x+c • w) :=
    funext fun w => tiltPotential_score (hP.differentiable (by norm_num)) x w c j
  have he : (fun w => c * directional P (basisDir j) (x+c • w)) =
      tiltGrad P x c j := funext fun w =>
    (tiltGrad_affine (hP.differentiable (by norm_num)) x w c j).symm
  have hA : Differentiable ℝ (fun w : V ι => w.ofLp j) := (EuclideanSpace.proj (𝕜:=ℝ) j).differentiable
  have hC : ContDiff ℝ 2 (fun w : V ι => P (x+c • w)) :=
    hP.comp (show ContDiff ℝ 2 (fun w : V ι => x+c • w) by fun_prop)
  have hC' : ContDiff ℝ (1+1) (fun w : V ι => P (x+c • w)) := by convert hC using 1; norm_num
  have hB : Differentiable ℝ (tiltGrad P x c j) :=
    (directional_contDiff (n:=1) hC' (basisDir j)).differentiable_one
  rw [hs,show (fun w : V ι => w.ofLp j + c*directional P (basisDir j) (x+c • w)) =
      (fun w => w.ofLp j + tiltGrad P x c j w) from funext fun w => congrArg (w.ofLp j + ·) (congrFun he w)]
  change directional (fun w => w.ofLp j + tiltGrad P x c j w) (basisDir i) z = _
  rw [directional_add hA hB]
  change partialD i (fun w : V ι => w.ofLp j) z + partialD i (tiltGrad P x c j) z = _
  rw [partial_coord,tiltGrad_deriv_affine hP]
  have hpD := ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one (x+c • z)).hasFDerivAt
  let ev := ContinuousLinearMap.apply ℝ ℝ (basisDir j)
  have heq := (ev.hasFDerivAt.comp (x+c • z) hpD).fderiv
  have heq' := congrArg (fun p : V ι→L[ℝ]ℝ => p (basisDir i)) heq
  change fderiv ℝ (directional P (basisDir j)) (x+c • z) (basisDir i) = _ at heq'
  rw [show directional (directional P (basisDir j)) (basisDir i) (x+c • z) = _ from heq']
  rfl

theorem tiltPotential_score_lipschitz {P : V ι→ℝ} (hP : ContDiff ℝ 2 P)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : HessianBounds P α β)
    (x : V ι) (c : ℝ) (i : ι) :
    LipschitzWith ⟨1+c^2*β, by positivity⟩ (partialD i (tiltPotential P x c)) := by
  have hG := gradient_lipschitz_of_bounds hP hα hβ hB
  have hD := ColdStartV13.PosteriorMoments.lipschitz_fderiv_of_gradient hG
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  simp only [dist_eq_norm,tiltPotential_score (hP.differentiable (by norm_num))]
  rw [show z.ofLp i + c*directional P (basisDir i) (x+c • z)-
      (z'.ofLp i + c*directional P (basisDir i) (x+c • z')) =
      (z-z').ofLp i + c*((fderiv ℝ P (x+c • z)-fderiv ℝ P (x+c • z')) (basisDir i)) by
      unfold directional; simp only [PiLp.sub_apply,sub_apply]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h := hD.norm_sub_le (x+c • z) (x+c • z')
  change ‖fderiv ℝ P (x+c • z)-fderiv ℝ P (x+c • z')‖ ≤ β*‖(x+c • z)-(x+c • z')‖ at h
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul] at h
  have hI : ‖basisDir i‖ = 1 := by simp [basisDir]
  have hop := (fderiv ℝ P (x+c • z)-fderiv ℝ P (x+c • z')).le_opNorm (basisDir i)
  rw [hI,mul_one] at hop
  calc _ ≤ ‖z-z'‖ + ‖c‖*(β*(‖c‖*‖z-z'‖)) :=
        add_le_add (PiLp.norm_apply_le (z-z') i) (mul_le_mul_of_nonneg_left (hop.trans h) (norm_nonneg _))
    _ = (1+c^2*β)*‖z-z'‖ := by
      rw [Real.norm_eq_abs,← sq_abs c]
      ring

set_option maxHeartbeats 800000 in
theorem tiltPotential_hessian_upper {P : V ι→ℝ} (hP : ContDiff ℝ 2 P)
    {α β : ℝ} (hB : HessianBounds P α β) (x z : V ι) (c : ℝ) (q : ι→ℝ) :
    (∑ i, ∑ j, q i * (partialD i (partialD j (tiltPotential P x c)) z * q j)) ≤
      (1+c^2*β)*(∑ i, (q i)^2) := by
  let v : V ι := WithLp.toLp 2 q
  let T := fderiv ℝ (fderiv ℝ P) (x+c • z)
  have hv : (∑ i, q i • basisDir i) = v := basisDir_sum v
  have hNorm : ‖v‖^2 = ∑ i, (q i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl (fun i _ => by simp [v,Real.norm_eq_abs,sq_abs])
  have hT : (∑ i, ∑ j, q i * (T (basisDir i) (basisDir j) * q j)) = T v v := by
    have hArg (w : V ι) : T w v = ∑ j, q j * T w (basisDir j) := by
      rw [← hv,map_sum]
      simp only [map_smul,smul_eq_mul]
    have hLeft : T v v = ∑ i, q i*T (basisDir i) v := by
      nth_rw 1 [← hv]
      rw [map_sum]
      simp only [_root_.sum_apply,map_smul,smul_apply,smul_eq_mul]
    rw [hLeft]
    apply sum_congr rfl
    intro i _
    rw [hArg,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hD (i : ι) : (∑ j : ι, q i*((if j=i then 1 else 0)*q j)) = (q i)^2 := by
    simp [mul_ite,ite_mul,pow_two]
  simp_rw [tiltPotential_hessian hP]
  have he (i j : ι) :
      q i * (((if j=i then 1 else 0)+c^2*T (basisDir i) (basisDir j))*q j) =
      q i*((if j=i then 1 else 0)*q j)+c^2*(q i*(T (basisDir i) (basisDir j)*q j)) := by ring
  change (∑ i, ∑ j, q i * (((if j=i then 1 else 0)+c^2*T (basisDir i) (basisDir j))*q j)) ≤ _
  have hRow (i : ι) : (∑ j, q i * (((if j=i then 1 else 0)+c^2*T (basisDir i) (basisDir j))*q j)) =
      (q i)^2 + c^2*(∑ j, q i*(T (basisDir i) (basisDir j)*q j)) := by
    simp only [he,sum_add_distrib,← mul_sum,hD]
  simp only [hRow,sum_add_distrib]
  rw [show (∑ i, c^2*(∑ j, q i*(T (basisDir i) (basisDir j)*q j))) =
    c^2 * (∑ i, ∑ j, q i*(T (basisDir i) (basisDir j)*q j)) from (mul_sum ..).symm,hT]
  have h := (hB (x+c • z) v).2
  change T v v ≤ β*‖v‖^2 at h
  rw [hNorm] at h
  calc _ ≤ (∑ i, q i^2)+c^2*(β*(∑ i, q i^2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    _ = _ := by ring

end
end ColdStartV13.GainHeatTiltCoordinates
