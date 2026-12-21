import ColdStartV13.V13SignedAngularSource
import ColdStartV13.V13SignedAngularActualReadoutPrice
import ColdStartV13.V13SignedAngularRadiusCancellation
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13GainPhysicalSolution
open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
namespace ColdStartV13.VisitGaussianSignedRows
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 1900000 in
/-- Expose smoothness of the exact ordered solution, including the force path, by the same uniqueness argument used to prove the actual signed readout envelope. No regularity postulate on Y or Q is required. -/
theorem original_analytic {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) :
    ContDiff ℝ ω Y ∧ ContDiff ℝ ω Q:=by
  let ρ:=Real.sqrt (1-t^2-θ^2)
  let w:=r*ρ
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  let G:=orderedGain t θ
  let d:=affine (ι:=ι) r t θ
  let B:=orderedOp (ι:=ι) r t θ
  have hρ:0<ρ:=Real.sqrt_pos.mpr (by linarith)
  have hw:0<w:=mul_pos hr hρ
  have hrw(s:UnitInterval):w≤width r t θ s:=(width_bounds hr hr1 hd s).2.1
  have hw₁(s:UnitInterval):width r t θ s≤1:=(width_bounds hr hr1 hd s).2.2
  have hG(s:UnitInterval):energy (fun j=>G j s)≤1:=orderedGain_bound hd.le s
  have hMass:(∑ j,‖-(r^2) • G j‖ * ∫ u in Set.Icc (0:ℝ) 1,|slope t θ j u|)≤1 :=
    (signed_kernel_mass hr t θ).trans
      ((mul_le_mul (pow_le_one₀ hr.le hr1 (n:=2)) hd.le (by positivity) zero_le_one).trans_eq (by norm_num))
  have hα:(a₀:ℝ)*(1:NNReal)≤1/8:=by change a*1≤_;linarith
  obtain ⟨Z,hZc,hZE,_⟩:=gain_center_solution_and_budget (L:=1) hk (show 0<a₀ from ha) hr hw hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode (width r t θ) hrw hw₁ G hG (slope t θ) (slope_integrable t θ)
    hα (by simpa only [NNReal.coe_one] using hMass)
  let C:=fun p:X=>pathForce F
    (scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)) (width r t θ) (fun s=>hw.trans_le (hrw s)) (Z p)
  have hC(p:X)(s:UnitInterval):C p s=posteriorForce F (width r t θ s) (Z p s):=rfl
  have hZp(p:X):Z p=d p+B (C p):=by
    have ht:Z p-d p=B (C p):=by
      apply ContinuousMap.ext
      intro u
      have hu:projIcc (0:ℝ) 1 zero_le_one (u:ℝ)=u:=projIcc_of_mem zero_le_one u.2
      rw [←hu]
      have h:=hZE p (u:ℝ)
      change (Z p-d p) (projIcc (0:ℝ) 1 zero_le_one (u:ℝ))=_ at h
      rw [h]
      change _ = gainOperator _ (slope t θ) (slope_integrable t θ) (C p) _
      rw [gainOperator_kernel]
      rfl
    exact sub_eq_iff_eq_add'.mp ht
  have hB:‖B‖≤1:=(gainOperator_norm_le («E»:=E) _ _ (slope_integrable t θ)).trans hMass
  have hCD(p:X):‖Q p-C p‖≤a*‖Y p-Z p‖:=by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    simp only [ContinuousMap.sub_apply,hQ,hC]
    have hFL := actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode (width r t θ s) (hw.trans_le (hrw s)) (hw₁ s)
    have hF₁ : ContDiff ℝ 1 F := by
      have hL:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
      exact hU.comp hL
    have hL := lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
    have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)
    have hEq : meanForce (gibbs F) F (width r t θ s)=posteriorForce F (width r t θ s) :=
      funext (meanForce_eq_gradient_smoothed hF₁ hL hZ (hw.trans_le (hrw s)))
    change ‖posteriorForce F (width r t θ s) (Y p s)-posteriorForce F (width r t θ s) (Z p s)‖≤_
    rw [←hEq]
    exact (hFL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ((Y p-Z p).norm_coe_le_norm s) ha.le)
  have he:Y=Z:=by
    funext p
    have hE:Y p-Z p=B (Q p-C p):=by
      rw [map_sub,hY,hZp]
      change (affine r t θ p+B (Q p))-(affine r t θ p+B (C p))=_
      abel
    have hN:‖Y p-Z p‖≤a*‖Y p-Z p‖:=calc
      _ = ‖B (Q p-C p)‖ := congrArg norm hE
      _ ≤ ‖B‖*‖Q p-C p‖:=B.le_opNorm _
      _ ≤ ‖Q p-C p‖:=mul_le_of_le_one_left (norm_nonneg _) hB
      _ ≤ _:=hCD p
    have hn:‖Y p-Z p‖=0:=by nlinarith [norm_nonneg (Y p-Z p),hN]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have hYc:ContDiff ℝ ω Y:=he.symm ▸ hZc
  have hQe:Q=C:=by
    funext p
    apply ContinuousMap.ext
    intro s
    rw [hQ,hC,he]
  have hF₁:ContDiff ℝ 1 F:=by
    have hL:ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E→L[ℝ]E):=ContinuousLinearMap.contDiff _
    exact hU.comp hL
  have hFL:=ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip
  have hFc:=ColdStartV13.V13PosteriorForce.scaled_strongConvexOn ha.le hsc
  have hCV:ConvexOn ℝ univ F:=strongConvexOn_zero.mp (hFc.mono (by positivity))
  let κ₀:NNReal:=⟨w/2,by positivity⟩
  have hk₀:0<κ₀:=by change (0:ℝ)<w/2;positivity
  have hS(s:UnitInterval):2*(κ₀:ℝ)≤width r t θ s:=by
    change 2*(w/2)≤width r t θ s
    linarith [hrw s]
  have hQc:ContDiff ℝ ω Q:=by
    rw [hQe]
    let PF:=pathForce F (scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)) (width r t θ) (fun s=>hw.trans_le (hrw s))
    have hPF:ContDiff ℝ ω PF:=by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact (pathForce_analytic F (show 0<a₀ from ha) hF₁ hCV hFL _
        (width r t θ) (fun s=>hw.trans_le (hrw s)) hk₀ hS y).contDiffAt
    exact hPF.comp hZc
  exact ⟨hYc,hQc⟩
end
end ColdStartV13.VisitGaussianSignedRows
#print axioms ColdStartV13.VisitGaussianSignedRows.original_analytic
