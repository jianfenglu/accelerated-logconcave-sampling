import ColdStartV13.VisitGaussianCubeAndFejer
import ColdStartV13.VisitFreshAutomaticRMS
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.VisitCoefficientCubeRegularity
open Set ColdStartV13.Quadrature MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitController
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitGaussianTerminalStencil ColdStartV13.VisitGaussianPhysicalB
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.RegSpacePathForces
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.VisitArrayConditioning
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.CurvatureBridge
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianLocalMismatch ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.GaussianSobolev ColdStartV13.GainActualForwardClock
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)

theorem smooth_lip {U:E→ℝ} {κ a r t θ:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsm:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) :
    ∃K:ℝ≥0,LipschitzWith K Y ∧ LipschitzWith (⟨a,ha.le⟩*K) Q := by
  let A:=gainAffinePath (ι:=Fin d) r (orderedGain t θ)
  let O:=orderedOp (ι:=Fin d) r t θ
  have hO:‖O‖≤3:=by exact_mod_cast ColdStartV13.SignedAngularSource.actual_norm_le (ι:=Fin d) hr hr1 hd
  let μ:=gibbs (scaledPotential U a)
  let a₀:ℝ≥0:=⟨a,ha.le⟩
  have hc (p p':X) : ‖Q p-Q p'‖≤a*‖Y p-Y p'‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg ha.le (norm_nonneg _))).2
    intro u
    have hgu:=width_bounds hr hr1 hd u
    have hL:=actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ (hgu.1.trans_le hgu.2.1) hgu.2.2
    have hq p:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha hr hr1 hU hsc hLip x₀ hmode hd (Y p) (Q p) (hQ p) u
    change ‖Q p u-Q p' u‖≤_
    rw [hq p,hq p']
    exact (hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ((show ‖Y p u-Y p' u‖≤‖Y p-Y p'‖ by simpa only [ContinuousMap.sub_apply] using (Y p-Y p').norm_coe_le_norm u)) ha.le)
  let K:ℝ≥0:=2*‖A‖₊
  have hYL:LipschitzWith K Y:=by
    apply LipschitzWith.of_dist_le_mul
    intro p p'
    have eq:Y p-Y p'=A (p-p')+O (Q p-Q p') := by
      rw [hY p,hY p',map_sub,map_sub]
      change A p+O (Q p)-(A p'+O (Q p'))=A p-A p'+(O (Q p)-O (Q p'))
      abel
    have h : ‖Y p-Y p'‖≤‖A‖*‖p-p'‖+3*(a*‖Y p-Y p'‖) := calc
             _=‖A (p-p')+O (Q p-Q p')‖:=congrArg norm eq
             _≤‖A (p-p')‖+‖O (Q p-Q p')‖:=norm_add_le _ _
             _≤_:=add_le_add (A.le_opNorm _) ((O.le_opNorm _).trans (mul_le_mul hO (hc p p') (norm_nonneg _) (by norm_num)))
    rw [dist_eq_norm,dist_eq_norm];change _≤(2:ℝ)*‖A‖*‖p-p'‖
    nlinarith only [h,mul_nonneg (norm_nonneg (Y p-Y p')) (show 0≤1/8-a*3 by linarith only [hsm]),mul_nonneg (norm_nonneg (Y p-Y p')) (by norm_num : (0:ℝ)≤3/4)]
  refine ⟨K,hYL,?_⟩
  apply LipschitzWith.of_dist_le_mul;intro p p'
  rw [dist_eq_norm,dist_eq_norm]
  apply (hc p p').trans
  change a*‖Y p-Y p'‖≤(a*(K:ℝ))*‖p-p'‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hYL.norm_sub_le p p') ha.le

theorem pack_lip (x:E) : ∃ K:ℝ≥0,LipschitzWith K (fun z:E×E=>packed x z.1 z.2) := by
  let g:E×E→L[ℝ]X:=(includeBlock (some false)).comp (ContinuousLinearMap.fst ℝ E E)+(includeBlock (some true)).comp (ContinuousLinearMap.snd ℝ E E)
  have he:(fun z:E×E=>packed x z.1 z.2)=(fun z=>includeBlock none x+g z) := by
    funext z;apply PiLp.ext;intro k
    rcases k with ⟨_|b,j⟩
    · simp [packed,g,includeBlock_apply]
    · cases b <;> simp [packed,g,includeBlock_apply]
  rw [he];exact ⟨_,(LipschitzWith.const (α:=E×E) (includeBlock none x)).add g.lipschitzWith⟩

theorem endpoint_mem (x:E) (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)))
    (Y:X→Path) {K:ℝ≥0} (hY:LipschitzWith K Y) :
    MemLp (fun z:E×E=>Y (packed x (Ψ z).1 (Ψ z).2) ⟨1,by norm_num⟩) 2 ((stdGaussian E).prod (stdGaussian E)) := by
  obtain ⟨Kp,hp⟩:=pack_lip x
  have ha:LipschitzWith (1:ℝ≥0) (fun f:Path=>f ⟨1,by norm_num⟩):=by
    apply LipschitzWith.of_dist_le_mul;intro f g
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul,ContinuousMap.sub_apply] using (f-g).norm_coe_le_norm ⟨1,by norm_num⟩
  exact (VisitFreshAutomaticRMS.of_lip ((stdGaussian E).prod (stdGaussian E)) _ (ha.comp (hY.comp hp))).comp_measurePreserving hΨ

end
end ColdStartV13.VisitCoefficientCubeRegularity
#print axioms ColdStartV13.VisitCoefficientCubeRegularity.smooth_lip
#print axioms ColdStartV13.VisitCoefficientCubeRegularity.endpoint_mem

