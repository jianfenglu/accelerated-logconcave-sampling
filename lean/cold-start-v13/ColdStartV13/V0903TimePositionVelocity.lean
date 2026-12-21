import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimePositionVelocity
open ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace lift lift_apply)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitJointPhaseWhite (Joint)
open VisitChartDivergence (push)
open VisitAmbientGainPDE (full)
open VisitGainNativeSpare (momentum)
noncomputable section
variable {n d:ℕ}
local notation "X" => Space d
local notation "B" => ArraySpace n d
local notation "S" => State d n

/-- The first coordinate of the actual physical clock drift follows
by differentiating the *same chart's* true root shear. Its unit
coefficient is the derivative of the original time slot. -/
theorem actual (C:S≃S) (dC:Differentiable ℝ C) (i:Fin n)
    (shear:∀x,(C x).1=x.1+(1/2:ℝ) • peek i (C x))
    (k:Joint X→ℝ) (c v:Fin n→ℝ) (vi:v i=1) (y:S) :
    let z := momentum k c (C.symm y)
    let V := push C (full k c v) y
    let R := V.2-lift v z
    V.1=(1/2:ℝ) • (z+peek i (0,R)) := by
  intro z V R
  let x := C.symm y
  let t := full k c v x
  let D := fderiv ℝ C x
  let F := fst ℝ X B
  have h₁ := (F.hasFDerivAt.comp x (dC x).hasFDerivAt)
  have h₂ := F.hasFDerivAt.add (((peek i).hasFDerivAt.comp x (dC x).hasFDerivAt).const_smul (1/2:ℝ))
  have same : F ∘ C=fun a=>F a+(1/2:ℝ) • peek i (C a) := funext shear
  have eq := h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a=>congrFun same a))
  have y₁ : V.1=(1/2:ℝ) • peek i V := by
    have h := DFunLike.congr_fun eq t
    change V.1=(0:X)+(1/2:ℝ) • peek i V at h
    simpa only [zero_add] using h
  have val : peek i (0,lift v z)=z := by
    ext j
    change lift v z (i,j)=z j
    rw [lift_apply,vi,one_mul]
  have sum : z+peek i (0,R)=peek i V := by
    have e : (0,R)=((0,V.2):S)-(0,lift v z) := by
      exact Prod.ext (sub_zero (0:X)).symm rfl
    rw [e,map_sub,val]
    change z+(peek i V-z)=peek i V
    abel
  rw [sum,y₁]
end
end ColdStartV13.V0903TimePositionVelocity
#assert_standard_axioms ColdStartV13.V0903TimePositionVelocity.actual
