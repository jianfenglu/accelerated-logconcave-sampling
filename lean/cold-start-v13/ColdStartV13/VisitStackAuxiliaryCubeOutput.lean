import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitLocalOutputTableEnergy
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitLocalActualRayEnvelope

namespace ColdStartV13.VisitStackAuxiliaryCubeOutput
open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.VisitStackScheduledReference
open ColdStartV13.GaussianObservationTwo ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.LocalOutputClockEnergy
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.GainActualForwardClock
open ColdStartV13.GaussianConvolution
open private psize from ColdStartV13.VisitCoefficients
open private actual_spatial_force_adjoint_eq from ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff BigOperators
noncomputable section
variable {d p : ℕ} {q L r : ℝ}
local notation "X" => Space d

def outputCentre (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1)
    (x : X) (z : X×X) (j : Cube p) : X :=
  let Θ := z+correction F hr hr1 (boxNode j) x z
  x+(r*tAt p (q^2) j) • Θ.1+(r*θAt p (q^2) L j) • Θ.2

/-- The actual arbitrary signed auxiliary output at every original
cube node is exactly its solved table row, for every (x,W,G),
not only for tape samples or the special zero-angle terminal ray. -/
theorem centre (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1)
    (x : X) (z : X×X) (j : Cube p) :
    outputCentre F hr hr1 x z j=F.localSolve r hr hr1 x z.1 z.2 j := by
  unfold outputCentre
  rw [F.localSolve_eq]
  simp only [correction,boxNode,pairWeights,Prod.fst_add,Prod.snd_add,localRight,localMatrix,coefficient,psize,
    smul_add,Finset.smul_sum,smul_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_smul,Finset.sum_add_distrib]
  abel

theorem radius (_F : Frame p q L X) (j : Cube p) :
    r*noiseScale (tAt p (q^2) j) (θAt p (q^2) L j)=r*scale p (q^2) L j := by
  rw [local_noise_scale,scale]

/-- On the literal auxiliary grid, the output force derivative is
already paid by the actual cube price, so no new completion point
or conditional distribution is needed for this term. -/
theorem force_test {U : X→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L X) (hr : 0<r) (hr1 : r≤1) (x : X) (z : X×X) (j : Cube p) (v : X) :
    let μ := gibbs (scaledPotential U a)
    let ρ := r*noiseScale (tAt p (q^2) j) (θAt p (q^2) L j)
    let J := fderiv ℝ (meanForce μ (scaledPotential U a) ρ) (outputCentre F hr hr1 x z j)
    ‖J v‖^2≤a*tableEnergy μ F hr hr1 x (WithLp.toLp 2 z) v := by
  intro μ ρ J
  let rj := r*scale p (q^2) L j
  let xj := F.localSolve r hr hr1 x z.1 z.2 j
  have hrj : 0<rj := mul_pos hr (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).1
  have hrj₁ : rj≤1 := (mul_le_of_le_one_right hr.le
    (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).2).trans hr1
  have hJ : J=fderiv ℝ (meanForce μ (scaledPotential U a) rj) xj := by
    dsimp only [J,ρ,rj,xj]
    rw [radius F j,centre F hr hr1 x z j]
  have h := actual_meanForce_adjoint_energy hk ha hrj hrj₁ hU hsc hLip x₀ hmode xj v
  change ‖(fderiv ℝ (meanForce μ (scaledPotential U a) rj) xj).adjoint v‖^2≤
    a*smoothHessian μ rj xj v v at h
  rw [actual_spatial_force_adjoint_eq hk ha hrj hU hsc hLip x₀ hmode xj] at h
  rw [hJ]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  unfold tableEnergy
  exact single_le_sum (fun k _=>by
    have hs := scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor k
    have hCurv := (v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1)
      ((mul_le_of_le_one_right hr.le hs.2).trans hr1) hsc (hU.differentiable one_ne_zero)
      hLip x₀ hmode).2.1 (localFibreY F hr hr1 x (WithLp.toLp 2 z) k) v
    have hKa : 0≤κ+a := add_nonneg ((by norm_num : (0:ℝ)≤1).trans hk) ha.le
    exact (mul_nonneg (div_nonneg ha.le hKa) (sq_nonneg ‖v‖)).trans hCurv.1)
    (Finset.mem_univ j)

end
end ColdStartV13.VisitStackAuxiliaryCubeOutput
#print axioms ColdStartV13.VisitStackAuxiliaryCubeOutput.centre
#print axioms ColdStartV13.VisitStackAuxiliaryCubeOutput.radius
#print axioms ColdStartV13.VisitStackAuxiliaryCubeOutput.force_test
