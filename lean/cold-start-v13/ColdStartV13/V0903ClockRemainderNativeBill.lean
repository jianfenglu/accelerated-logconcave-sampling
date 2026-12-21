import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903ClockRemainderJacobian
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
import ColdStartV13.VisitStackAuxiliaryBPNativeShear

/-! The transported Rβ squared norm is *identically* the W entry of
the original full-tree Ω bill, at the same raw state and physical
likelihood. The final position shear never changes this array entry. -/
namespace ColdStartV13.V0903ClockRemainderNativeBill
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost displacement)
open ColdStartV13.VisitTerminalFullArrayPack (native M)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (factor shearAmbient shearPack)
open ColdStartV13.V0903ClockRemainderJacobian (matrix)
noncomputable section
variable {d m h p:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

theorem cost_eq (C:S≃S)(v b:Fin m→ℝ)(k:Joint X→ℝ)(p:ℝ)(y:S):
    ENNReal.ofReal (‖matrix C v y (observedMark k p b C y)‖^2)=cost C v b k p y:=rfl

theorem unchanged (C D:S≃S)(hC:Differentiable ℝ C)(hD:Differentiable ℝ D)
    (hs:∀z,(C z).2=(D z).2)(v b:Fin m→ℝ)(k:Joint X→ℝ)(p:ℝ)(x:S):
    cost C v b k p (C x)=cost D v b k p (D x):=by
  let pick:=ContinuousLinearMap.snd ℝ X A
  have h:pick ∘ C=pick ∘ D:=funext hs
  have eq:=congrArg (fun f:S→A=>fderiv ℝ f x) h
  change fderiv ℝ (pick ∘ C) x=fderiv ℝ (pick ∘ D) x at eq
  rw [fderiv_comp x pick.differentiableAt (hC x),fderiv_comp x pick.differentiableAt (hD x)] at eq
  simp only [pick.fderiv] at eq
  have he (z:X):(fderiv ℝ C x ((0:X),lift v z)).2=(fderiv ℝ D x ((0:X),lift v z)).2:=
    DFunLike.congr_fun eq ((0:X),lift v z)
  unfold cost displacement observedMark
  simp only [Equiv.symm_apply_apply]
  unfold VisitNativeChronologicalBridge.dArray
  let z:X:=(InnerProductSpace.toDual ℝ X).symm (VisitActualPhaseMomentumL2.score k p
    (VisitActualNativeMomentumEnergy.rawRead b x))
  change ENNReal.ofReal (‖((fderiv ℝ C x) ((0:X),lift v z)).2-lift v z‖^2)=
    ENNReal.ofReal (‖((fderiv ℝ D x) ((0:X),lift v z)).2-lift v z‖^2)
  rw [he]

theorem actual (E:B p h d≃B p h d)(t:ℝ)(hd:Differentiable ℝ (native E))
    (hc:Differentiable ℝ (native (E.trans (shearPack t))))
    (v b:Fin (M p h)→ℝ)(k:Joint X→ℝ)(r:ℝ)(x:State d (M p h)):
    let C:=native (E.trans (shearPack t))
    ENNReal.ofReal (‖matrix C v (C x) (observedMark k r b C (C x))‖^2)=
      cost (native E) v b k r (native E x):=by
  intro C
  rw [cost_eq]
  apply unchanged C (native E) hc hd
  intro z
  change ((native (E.trans (shearPack t))) z).2=_
  rw [factor];rfl

end
end ColdStartV13.V0903ClockRemainderNativeBill
#assert_standard_axioms ColdStartV13.V0903ClockRemainderNativeBill.actual
