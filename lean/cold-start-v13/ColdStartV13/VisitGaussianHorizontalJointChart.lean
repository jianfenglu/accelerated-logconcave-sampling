import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.VisitGaussianHorizontalPrefixBC

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularJointSeeds
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open private ColdStartV13.SignedAngularSource.orderedOp_at
  ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.VisitGaussianHorizontalJointChart
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

omit [DecidableEq ι] in
theorem orderedOp_horiz_scale (r t:ℝ):
    (orderedOp (ι:=ι) r t 0)=t^2 • orderedOp r 1 0:=by
  have hK(i s:ℝ):orderedKernel r t 0 i s=t^2*orderedKernel r 1 0 i s:=by
    let p:=projIcc (0:ℝ) 1 zero_le_one i
    by_cases hp:s∈Icc (0:ℝ) (p:ℝ)
    · by_cases hH:s∈V13OrderedGainGeometry.leg false
      · simp [orderedKernel,gainKernel,prefixWeight,p,hp,V13OrderedGainGeometry.slope,hH,
          orderedGain,ContinuousMap.smul_apply,smul_eq_mul]
        ring
      · simp [orderedKernel,gainKernel,prefixWeight,p,hp,V13OrderedGainGeometry.slope,hH,
          orderedGain,ContinuousMap.smul_apply,smul_eq_mul]
    · simp [orderedKernel,gainKernel,prefixWeight,p,hp]
  apply ContinuousLinearMap.ext
  intro Q
  apply ContinuousMap.ext
  intro u
  have hu:projIcc (0:ℝ) 1 zero_le_one (u:ℝ)=u:=Subtype.ext (congrArg Subtype.val
    (projIcc_of_mem zero_le_one u.2))
  simp only [_root_.smul_apply,ContinuousMap.smul_apply]
  rw [←hu,ColdStartV13.SignedAngularSource.orderedOp_at,ColdStartV13.SignedAngularSource.orderedOp_at]
  simp_rw [hK,mul_smul]
  rw [integral_smul]

omit [DecidableEq ι] in
theorem orderedOp_horizontal (r t θ:ℝ):
    (orderedOp (ι:=ι) r t θ)=orderedOp r 0 θ+t^2 • orderedOp r 1 0:=by
  rw [orderedOp_poly r t θ,orderedOp_horiz_scale r t,orderedOp_poly r 0 θ,
    orderedOp_horiz_scale r 0]
  have hzero:((0:ℝ)^2) • (orderedOp (ι:=ι) r 1 0)=0:=by
    apply ContinuousLinearMap.ext
    intro Q
    apply ContinuousMap.ext
    intro u
    apply PiLp.ext
    intro i
    change (0:ℝ)^2 * (orderedOp r 1 0 Q u) i=0
    simp
  rw [hzero,zero_add]
  exact add_comm (t^2 • (orderedOp (ι:=ι) r 1 0)) (θ^2 • orderedOp r 0 1)

omit [DecidableEq ι] in
theorem affine_horizontal (r t θ:ℝ) (x:X):
    affine r t θ x=affine r 0 θ x+t • (affine r 1 0 x-affine r 0 0 x):=by
  apply ContinuousMap.ext
  intro u
  simp only [affine,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    gainAffinePath_apply]
  apply PiLp.ext
  intro i
  simp [scalarRead_apply,gainAffineCoefficients,Fintype.sum_option,PiLp.add_apply,
    PiLp.smul_apply,PiLp.sub_apply,orderedGain,smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Joint smoothness of the true ordered Volterra force when the
horizontal gain and all physical input slots are varied. The vertical
leg still occurs first: only the two labels of the radicand's
squares are switched in the generic implicit-function argument. -/
theorem actual_paths {F:E→ℝ} {a:NNReal} {r θ:ℝ} (n:ℕ) (hn:n≠0)
    (hr:0<r) (hr1:r≤1) (hsmall:(a:ℝ)*3≤1/8)
    (hG:ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hForce:∀q,0<q→q≤r→LipschitzWith a (posteriorForce F q)):
    ∃Y Q:ℝ×X→Path,
      (∀p,p.1^2+θ^2<1→ContDiffAt ℝ n Y p ∧ ContDiffAt ℝ n Q p) ∧
      ∀p,p.1^2+θ^2<1→Y p=affine r p.1 θ p.2+orderedOp r p.1 θ (Q p) ∧
        ∀u,Q p u=posteriorForce F (width r p.1 θ u) (Y p u):=by
  let h:=orderedGain 0 1 true
  let v:=orderedGain 1 0 false
  have hh(u:UnitInterval):|h u|≤1:=by
    change |1*vertRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).1]
    exact (ramp_bounds u).2.1
  have hv(u:UnitInterval):|v u|≤1:=by
    change |1*horizRamp (u:ℝ)|≤1
    rw [one_mul,abs_of_nonneg (ramp_bounds u).2.2.1]
    exact (ramp_bounds u).2.2.2
  have hW(z:ℝ)(u:UnitInterval):
      r*Real.sqrt (radicand θ (signedAngle 1 z) h v u)=width r (signedAngle 1 z) θ u:=by
    congr 2
    simp [radicand,orderedGain,h,v,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,smul_eq_mul]
    ring
  have hs:(3:NNReal)*a<1:=by
    have hh':(3:ℝ)*(a:ℝ)<1:=by linarith
    exact_mod_cast hh'
  obtain ⟨Y,Q,hreg,he⟩:=joint_rows n hn (Function.uncurry (posteriorForce F)) hG
    (t:=θ) (ψ:=1) hr h v hh hv (orderedOp r 0 θ) (orderedOp r 1 0)
    (gainAffinePath r (orderedGain 0 θ))
    (gainAffinePath r (orderedGain 1 0)-gainAffinePath r (orderedGain 0 0)) hForce
    (fun z hz=>by
      rw [←orderedOp_horizontal]
      exact ColdStartV13.SignedAngularSource.actual_norm_le hr hr1 (by linarith)) hs
  let L:=fun p:ℝ×X=>(1/2-p.1,p.2)
  have hL:ContDiff ℝ n L:=(contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hτ(p:ℝ×X):signedAngle 1 (L p).1=p.1:=by unfold L signedAngle;ring
  have hd(p:ℝ×X)(hp:p.1^2+θ^2<1):θ^2+(signedAngle 1 (L p).1)^2<1:=by
    rw [hτ];linarith
  refine ⟨Y ∘ L,Q ∘ L,fun p hp=>⟨((hreg (L p) (hd p hp)).1).comp p hL.contDiffAt,
    ((hreg (L p) (hd p hp)).2).comp p hL.contDiffAt⟩,fun p hp=>⟨?_,?_⟩⟩
  · have R:=(he (L p) (hd p hp)).1
    change Y (L p)=affine r 0 θ p.2+signedAngle 1 (L p).1 • (affine r 1 0 p.2-affine r 0 0 p.2)+_ at R
    rw [hτ,←affine_horizontal,←orderedOp_horizontal] at R
    exact R
  · intro u
    have R:=(he (L p) (hd p hp)).2 u
    change Q (L p) u=posteriorForce F
      (r*Real.sqrt (radicand θ (signedAngle 1 (L p).1) h v u)) (Y (L p) u) at R
    rw [hW,hτ] at R
    exact R
end
end ColdStartV13.VisitGaussianHorizontalJointChart
#print axioms ColdStartV13.VisitGaussianHorizontalJointChart.actual_paths
