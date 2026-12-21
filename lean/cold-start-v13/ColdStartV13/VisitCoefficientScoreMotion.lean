import ColdStartV13.VisitCoefficientMaterialLaw
import ColdStartV13.VisitCoefficientActualSlots
import ColdStartV13.ForceTestedFrechet
/-! Spatial smoothness of the actual velocity and the gradient of the
negative log input law. The latent prior here is an arbitrary probability
law: Gaussian observation, not prior smoothness, supplies the needed jets. -/
namespace ColdStartV13.VisitCoefficientScoreMotion
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientActualSlots
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.GaussianConvolution ColdStartV13.HeatEquation ColdStartV13.ForceTestedFrechet
open private actual_negLogDensity_eq from ColdStartV13.HeatPositiveCurvatureDeBruijn
open private quad_hd from ColdStartV13.VisitCoefficientArrayCurvature
open scoped ContDiff
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem ell_smooth (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) :
    ContDiff ℝ 3 (ell μ β) := by
  let ν := ColdStartV13.RetainedWarmLikelihood.scaledPrior μ β
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun p : X => β • p) μ by fun_prop)).mpr inferInstance
  let P := smoothedPotential ν (√(1-β^2))
  have h0 : LipschitzWith (1:NNReal) (fderiv ℝ (fun _ : X => (0:ℝ))) := by
    have hz : fderiv ℝ (fun _ : X => (0:ℝ)) = fun _ => 0 := funext (fun _ => fderiv_const_apply _)
    rw [hz]
    exact LipschitzWith.of_dist_le_mul (fun x y => by simp)
  have hP : ContDiff ℝ 3 P := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have h := shiftedPotential_analytic ν (fun _ => 0) (a:=1) (by norm_num) contDiff_const h0
      (Real.sqrt_pos.mpr (sub_pos.mpr hb)) 0 x
    simpa only [P,zero_add] using (h.contDiffAt (n:=3))
  have he : ell μ β = fun y => -P y-log (prefactor X 1)+‖y‖^2/2 := by
    funext y
    have h := congrFun (actual_negLogDensity_eq ν (sub_pos.mpr hb)) y
    unfold ell
    change _ = -smoothedPotential ν _ y-_+_
    rw [← h,neg_neg]
  rw [he]
  exact (hP.neg.sub contDiff_const).add ((contDiff_norm_sq ℝ).div_const _)

theorem z_C2 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) :
    ContDiff ℝ 2 (z μ β) := by
  have h : ContDiff ℝ 2 (fderiv ℝ (ell μ β)) :=
    (ell_smooth μ hb).fderiv_right (by norm_num)
  exact ((toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp h).const_smul _

theorem velocity_C2 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) : ContDiff ℝ 2 (velocity (d:=d) μ β e h) :=
  (lift h).contDiff.comp ((z_C2 μ hb).comp (normalizedRead β e).contDiff)

theorem score_direction (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e : Fin m→ℝ) (y u : Y) :
    fderiv ℝ (arrayV μ β e) y u =
      inner ℝ y u - inner ℝ (z μ β (normalizedRead β e y)) ((lift e).adjoint u) := by
  let R := normalizedRead (d:=d) β e
  have hR := ((ell_contDiff μ hb).differentiable (by norm_num) (R y)).hasFDerivAt.comp y R.hasFDerivAt
  have hd := (((quad_hd y).sub hR).sub_const (log (prefactor X 1))).fderiv
  have hW : arrayV μ β e = fun x : Y => quad x-ell μ β (R x)-log (prefactor X 1) :=
    funext (actual_log_density μ hb e)
  rw [hW,show fderiv ℝ (fun x : Y => quad x-ell μ β (R x)-log (prefactor X 1)) y = _ from hd,z_test]
  change inner ℝ y u - fderiv ℝ (ell μ β) (R y) (β⁻¹ • _) = _
  simp only [map_smul,smul_eq_mul,div_eq_mul_inv]
  dsimp only [R]
  rw [mul_comm]
  rfl

theorem Q_symmetric (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (y u v : X) : inner ℝ (Q μ β y v) u = inner ℝ (Q μ β y u) v := by
  rw [Q_test μ hb,Q_test μ hb]
  have hD := ((ell_contDiff μ hb).fderiv_right (m:=1) (by norm_num)).differentiable_one y
  have h (a b : X) : fderiv ℝ (fun x => fderiv ℝ (ell μ β) x a) y b =
      fderiv ℝ (fderiv ℝ (ell μ β)) y b a := by
    let ev := ContinuousLinearMap.apply ℝ ℝ a
    have h := (ev.hasFDerivAt.comp y hD.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ fderiv ℝ (ell μ β)) y b = _
    rw [h];rfl
  rw [h u v,h v u,(ell_contDiff μ hb).contDiffAt.isSymmSndFDerivAt (by norm_num) v u]

theorem z_time (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hb : β^2<1)
    (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ) (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t)
    (y : Y) :
    HasDerivAt (fun s => z μ β (normalizedRead β (e s) y))
      (Q μ β (normalizedRead β (e t) y) ((lift h).adjoint y)) t := by
  have h := ((z_C1 μ hb).differentiable_one (normalizedRead β (e t) y)).hasFDerivAt.comp_hasDerivAt
    t (moving_read h he y)
  apply h.congr_deriv
  simp only [Q,map_smul,smul_apply]

theorem score_direction_time (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ}
    (hb : β^2<1) (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ)
    (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t) (y u : Y) :
    HasDerivAt (fun s => fderiv ℝ (arrayV μ β (e s)) y u)
      (-(fderiv ℝ (fun a => inner ℝ (velocity μ β (e t) h a) a) y u)) t := by
  let b := normalizedRead β (e t) y
  let w := velocity μ β (e t) h
  have hu : HasDerivAt (fun s => (lift (e s)).adjoint u) ((lift h).adjoint u) t := by
    simpa only [normalizedRead,inv_one,smul_apply,one_smul] using (moving_read (β:=1) h he u)
  have ha := ((z_time μ hb e h he y).inner ℝ hu).const_sub (inner ℝ y u)
  have hw := ((velocity_C2 μ hb (e t) h).differentiable (by norm_num) y).hasFDerivAt
  have hd := fderiv_inner_apply ℝ hw.differentiableAt (differentiableAt_id (x:=y)) u
  simp_rw [score_direction μ hb]
  apply ha.congr_deriv
  change -(_+_) = -(fderiv ℝ (fun a => inner ℝ (velocity μ β (e t) h a) a) y u)
  rw [show fderiv ℝ (fun a => inner ℝ (velocity μ β (e t) h a) a) y u = _ from hd]
  simp only [fderiv_id,ContinuousLinearMap.id_apply,id_eq]
  rw [show fderiv ℝ (velocity μ β (e t) h) y u = lift h (Q μ β b ((lift (e t)).adjoint u)) from
    velocity_spatial_derivative μ hb (e t) h y u]
  change -(inner ℝ (z μ β b) ((lift h).adjoint u) + _) =
    -(inner ℝ ((lift h) (z μ β b)) u + inner ℝ ((lift h) _) y)
  rw [← (lift h).adjoint_inner_right (z μ β b) u,
    ← (lift h).adjoint_inner_right (Q μ β b ((lift (e t)).adjoint u)) y]
  exact congrArg (fun r => -(inner ℝ (z μ β b) ((lift h).adjoint u) + r))
    (Q_symmetric μ hb b ((lift (e t)).adjoint u) ((lift h).adjoint y))

end
end ColdStartV13.VisitCoefficientScoreMotion
#print axioms ColdStartV13.VisitCoefficientScoreMotion.ell_smooth
#print axioms ColdStartV13.VisitCoefficientScoreMotion.score_direction_time
