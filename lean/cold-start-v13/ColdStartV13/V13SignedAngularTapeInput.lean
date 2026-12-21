import ColdStartV13.V13SignedAngularMixedPartial
import ColdStartV13.V13SignedAngularVelocityGaussian
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularMarks
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock
open ColdStartV13.CurvatureBridge ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularMixedPartial
namespace ColdStartV13.SignedAngularTapeInput
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "P"=>C(UnitInterval,E)

theorem packed_cont (x:E):Continuous (fun p:E×E=>packed x p.1 p.2) := by
  unfold packed
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  rintro ⟨j,i⟩
  cases j with
  | none=>exact continuous_const
  | some q=>cases q with
    | false=>exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    | true=>exact (PiLp.continuous_apply 2 _ i).comp continuous_snd

/-- The original ordered disk has a single family simultaneously valid
for all horizontal and vertical Gaussian seeds. The evaluated midpoint
accelerations are continuous in the joint seeds, also at endpoint gain. -/
theorem tape_input {F:E→ℝ} {a:NNReal} {r t ψ:ℝ}
    (hr:0<r) (hr1:r≤1) (ht:t^2<1) (hsmall:(a:ℝ)*3≤1/8)
    (hG:ContDiffOn ℝ 2 (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hForce:∀q,0<q→q≤r→LipschitzWith a (posteriorForce F q)) (x:E):
    ∃ Y Q:E×E→ℝ→P,
      (∀p z,t^2+(signedAngle ψ z)^2<1 →
        Y p z=affine r t (signedAngle ψ z) (packed x p.1 p.2)+kernel r t ψ z (Q p z) ∧
        ∀u,Q p z u=posteriorForce F (width r t (signedAngle ψ z) u) (Y p z u)) ∧
      (∀p,ContDiffAt ℝ 2 (Y p) (1/2)∧ContDiffAt ℝ 2 (Q p) (1/2)) ∧
      (∀u:UnitInterval,Continuous (fun w:E×E=>deriv (deriv (Y w)) (1/2:ℝ) u)) ∧
      (∀u:UnitInterval,Continuous (fun w:E×E=>deriv (deriv (Q w)) (1/2:ℝ) u)) := by
  obtain ⟨T,U,hReg,hE⟩:=SignedAngularJointSeeds.actual_joint_paths (a:=a) (F:=F) (ψ:=ψ) (t:=t)
    2 (by decide) hr hr1 hsmall hG hForce
  let b:=fun p:E×E=>packed x p.1 p.2
  let Y:=fun (p:E×E) (z:ℝ)=>T (z,b p)
  let Q:=fun (p:E×E) (z:ℝ)=>U (z,b p)
  let m:ℝ:=1/2
  have hm:t^2+(signedAngle ψ m)^2<1:=by simpa [signedAngle,m] using ht
  have hYC(p:E×E):ContDiffAt ℝ 2 (Y p) m:=((hReg (m,b p) hm).1).comp m (contDiffAt_id.prodMk contDiffAt_const)
  have hQC(p:E×E):ContDiffAt ℝ 2 (Q p) m:=((hReg (m,b p) hm).2).comp m (contDiffAt_id.prodMk contDiffAt_const)
  have hC (f:ℝ×X→P)(hf:∀v:X,ContDiffAt ℝ 2 f (m,v)) (u:UnitInterval) :
      Continuous (fun p:E×E=>deriv (deriv (fun z=>f (z,b p))) m u):=by
    have hD:Continuous (fun q:X=>iteratedDeriv 2 (fun w=>f (w,q)) m) := continuous_iff_continuousAt.mpr
      (fun q=>(slice_mixed 2 0 (x:=q) (hf q)).continuousAt)
    have hh:=((ContinuousMap.evalCLM ℝ u : P→L[ℝ]E).continuous.comp hD).comp (packed_cont x)
    exact hh.congr (fun p=>by simp [b,Function.comp_def,iteratedDeriv_succ])
  exact ⟨Y,Q,fun p z hz=>hE (z,b p) hz,fun p=>⟨hYC p,hQC p⟩,hC T (fun q=>(hReg (m,q) hm).1),
    hC U (fun q=>(hReg (m,q) hm).2)⟩
end
end ColdStartV13.SignedAngularTapeInput
#print axioms ColdStartV13.SignedAngularTapeInput.packed_cont
#print axioms ColdStartV13.SignedAngularTapeInput.tape_input
