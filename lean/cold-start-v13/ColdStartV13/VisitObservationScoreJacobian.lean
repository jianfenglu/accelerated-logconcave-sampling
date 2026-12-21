import ColdStartV13.VisitObservationBochnerClosure
import ColdStartV13.VisitSpatialFluxEnergy
namespace ColdStartV13.VisitObservationScoreJacobian
open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianSobolev ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitSpatialJetEnergy ColdStartV13.GainActualForwardClock
open private ColdStartV13.VisitObservationBochner.obs_partial from ColdStartV13.VisitObservationBochner
open scoped Topology ContDiff NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

/-- Physical observation Hessian action in every direction, including
a direction chosen after observing z. Unlike a trace bound this costs
no dimension and controls the commutator with a spatial derivative. -/
theorem actual_score_matrix_energy {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) {r s:ℝ} (hr:0<r) (hs:0<s) (g:ℝ) (z u:E) :
    let F := scaledPotential U a
    let W := obsPotential (gibbs F) X r g s
    (∑ j,(∑ i,partialD j (partialD i W) z*u i)^2) ≤
      2*(1+(r*g)^4*(2*(a:ℝ))^2)*‖u‖^2 := by
  intro F W
  let f := meanForce (gibbs F) F (r*s)
  let Φ := smoothedPotential (gibbs F) (r*s)
  let t := r*g
  let Y := shiftedCenter X r g
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hφ : ContDiff ℝ 2 Φ := smoothedPotential_contDiff _ (mul_pos hr hs)
  have hc (i:ι) : partialD i W = fun w:E=> w i+t*(f (Y w) i) := by
    funext w
    rw [ColdStartV13.VisitObservationBochner.obs_partial (gibbs F) X g hr hs w i]
    have h := (hφ.differentiable (by norm_num) (Y w)).hasGradientAt.hasFDerivAt.fderiv
    change _+t*(fderiv ℝ Φ (Y w) (basisDir i))=_
    rw [h,toDual_apply_apply]
    have he : inner ℝ (gradient Φ (Y w)) (basisDir i)=f (Y w) i := by
      rw [←meanForce_eq_gradient_smoothed hF hL hZ (mul_pos hr hs)]
      simp [basisDir,EuclideanSpace.inner_single_right,f]
    rw [he]
  let D := fderiv ℝ f (Y z)
  have hFd : DifferentiableAt ℝ f (Y z) := by
    have h := actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode 1
    have h' := h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (r*s,Y z)∈Ioi (0:ℝ) ×ˢ (univ:Set E) from ⟨mul_pos hr hs,trivial⟩))
    exact (h'.comp (Y z) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have hJ (j i:ι) : partialD j (partialD i W) z=(basisDir j) i+t^2*(D (basisDir j) i) := by
    let L := t • ContinuousLinearMap.id ℝ E
    let A := EuclideanSpace.proj (𝕜:=ℝ) i
    have hY : HasFDerivAt Y L z := L.hasFDerivAt.const_add X
    have h : HasFDerivAt (fun w:E=>w i+t*(f (Y w) i)) _ z :=
      A.hasFDerivAt.add ((A.hasFDerivAt.comp z (hFd.hasFDerivAt.comp z hY)).const_mul t)
    rw [hc,partialD,h.fderiv]
    simp [L,D,A,pow_two,mul_assoc]
  let P := fun j=>inner ℝ u (D (basisDir j))
  have hP : (∑ j,(P j)^2)≤(2*(a:ℝ))^2*‖u‖^2 := by
    have h := actual_spatial_row_energy hk ha hU hsc hLip x₀ hmode (mul_pos hr hs) (Y z) u (n:=1) (by decide)
    have he : (∑ J:Fin 1→ι,(P (J 0))^2)=(∑ j,(P j)^2) := by
      exact (Equiv.funUnique (Fin 1) ι).sum_comp (fun j=>(P j)^2)
    have hm (J:Fin 1→ι) : (inner ℝ u ((iteratedFDeriv ℝ 1 f (Y z)) (fun j=>basisDir (J j))))=P (J 0) := by
      rw [iteratedFDeriv_one_apply]
    change (∑ J:Fin 1→ι,(inner ℝ u ((iteratedFDeriv ℝ 1 f (Y z)) (fun j=>basisDir (J j))))^2) ≤ _ at h
    simp only [hm,he,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at h
    exact h.trans_eq (by rw [mul_div_cancel_right₀ _ (mul_pos hr hs).ne',mul_comm (a:ℝ) 2])
  have hv (j:ι) : (∑ i,partialD j (partialD i W) z*u i)=u j+t^2*P j := by
    simp_rw [hJ,add_mul,mul_assoc]
    rw [sum_add_distrib,←Finset.mul_sum]
    simp [basisDir,P,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp_rw [hv]
  have h := sum_le_sum (s:=univ) (fun j _=>show (u j+t^2*P j)^2 ≤
    2*((u j)^2+t^4*(P j)^2) by nlinarith only [sq_nonneg (u j-t^2*P j)])
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,←EuclideanSpace.real_norm_sq_eq u] at h
  have hp := mul_le_mul_of_nonneg_left hP (show 0≤t^4 by positivity)
  change _≤2*(1+t^4*(2*(a:ℝ))^2)*‖u‖^2
  linarith only [h,hp]

end
end ColdStartV13.VisitObservationScoreJacobian
