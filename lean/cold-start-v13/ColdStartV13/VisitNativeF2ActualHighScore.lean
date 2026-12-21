import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitClockCurvatureInput

namespace ColdStartV13.VisitNativeAugmentedTest
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitPositionAugmentedHessian
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
local notation "X" => V I
local notation "F" => V K

def intoN (D : X→X→L[ℝ]F) (x : X) : F→L[ℝ]X := (D x).adjoint

omit [DecidableEq I] in
theorem adjoint_jet (D : X→X→L[ℝ]F) (x z v : X) (hD : DifferentiableAt ℝ D x) :
    (fderiv ℝ (intoN D) x v).adjoint z = fderiv ℝ (fun y=>D y z) x v := by
  let S₀ : (X→L[ℝ]F)→L[ℝ](F→L[ℝ]X) :=
    (ContinuousLinearMap.adjoint : (X→L[ℝ]F) ≃ₗᵢ[ℝ] (F→L[ℝ]X)).toContinuousLinearEquiv.toContinuousLinearMap
  let T₀ := ContinuousLinearMap.apply ℝ F z
  have h₁ : HasFDerivAt (intoN D) (S₀.comp (fderiv ℝ D x)) x :=
    S₀.hasFDerivAt.comp x hD.hasFDerivAt
  have h₂ : HasFDerivAt (fun y=>D y z) (T₀.comp (fderiv ℝ D x)) x :=
    T₀.hasFDerivAt.comp x hD.hasFDerivAt
  rw [h₁.fderiv,h₂.fderiv]
  change ((fderiv ℝ D x v).adjoint).adjoint z=fderiv ℝ D x v z
  rw [adjoint_adjoint]

omit [DecidableEq I] in
/-- The one-observation second score is exactly the chosen reference
curvature plus the fixed-observed native tested derivative cost.
Plug the real chart's A(y)=(L W_{dot η})(y) or the tested initial
inverse-transpose row here. The score v is held fixed by the derivative. -/
theorem tested_budget (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (D : X→X→L[ℝ]F) (x z : X) (hD : DifferentiableAt ℝ D x) :
    ‖hNRoot J hJ (intoN D) x z‖^2 =
      ‖hessianRoot J hJ x z‖^2+
      hsSq (std (I:=I)) (fderiv ℝ (fun y=>D y z) x) := by
  rw [hNRoot_budget J hJ hPSD]
  simp only [adjoint_jet D x z _ hD,hsSq]

omit [DecidableEq I] in
/-- At true spare gain, the two manuscript score normalizations differ
only by the actual radius. The right derivative is still at fixed A′
and with z frozen, so this is the exact input to the root HS bound. -/
theorem measured_budget (κ : Kernel X X) [IsMarkovKernel κ] (A J : X→ℝ)
    (hJ : ContDiff ℝ 2 J) (hPSD : ∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (D : X→X→L[ℝ]F) (q : X×X) (z : X) {β r : ℝ}
    (hD : DifferentiableAt ℝ D q.1)
    (hL : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A β)) q)
    (hz : momScore (Function.uncurry (relativeJointLog κ A β)) q=r • z) :
    ‖weightedScore (κ q.1) (hNRoot J hJ (intoN D) q.1) β q.2‖^2 =
      r^2*(‖hessianRoot J hJ q.1 z‖^2+
        hsSq (std (I:=I)) (fderiv ℝ (fun y=>D y z) q.1)) := by
  rw [←weighted_momScore_eq κ A β (hNRoot J hJ (intoN D)) q hL,hz,map_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,tested_budget J hJ hPSD D q.1 z hD]
end
end ColdStartV13.VisitNativeAugmentedTest
#print axioms ColdStartV13.VisitNativeAugmentedTest.tested_budget
#print axioms ColdStartV13.VisitNativeAugmentedTest.measured_budget

namespace ColdStartV13.VisitNativeF2StackScore
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitNativeAugmentedTest ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitPositionAugmentedHessian
open ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
noncomputable section
variable {m n d : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "A" => Array X n
local notation "F" => ArraySpace m d

/-- The exact native first F₂ multiplier with its literal fixed
radius diagonal, at one fixed realized observed array a′. -/
def multiplier (r : Slots m n) (R : Radii n) (C : S≃S) (b : Fin m→ℝ) (a' : F) (x : X) :
    X→L[ℝ]F :=
  let s := assignedRadius r R
  let hs := fun k=>(assignedRadius_pos r R k).ne'
  (scale s hs).toContinuousLinearMap.comp
    ((dArray C (C.symm (x,a'))-ContinuousLinearMap.id ℝ F).comp (lift b))

theorem multiplier_smooth (r : Slots m n) (R : Radii n) (C : S≃S) (b : Fin m→ℝ) (a' : F)
    (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm) :
    ContDiff ℝ 2 (multiplier r R C b a') := by
  let D : F→L[ℝ]F := (scale (d:=d) (assignedRadius r R)
    (fun k=>(assignedRadius_pos r R k).ne')).toContinuousLinearMap
  let j : (S→L[ℝ]S)→L[ℝ](F→L[ℝ]F) :=
    ((ContinuousLinearMap.compL ℝ F S F) (ContinuousLinearMap.snd ℝ X F)).comp
      ((ContinuousLinearMap.compL ℝ F S S).flip (ContinuousLinearMap.inr ℝ X F))
  let P : (F→L[ℝ]F)→L[ℝ](X→L[ℝ]F) :=
    ((ContinuousLinearMap.compL ℝ X F F) D).comp
      ((ContinuousLinearMap.compL ℝ X F F).flip (lift b))
  have hC₂ : ContDiff ℝ 2 (fderiv ℝ C) := hC.fderiv_right (by norm_num)
  have hI₂ : ContDiff ℝ 2 (fun x : X=>C.symm (x,a')) :=
    (hI.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hD : ContDiff ℝ 2 (fun x=>dArray C (C.symm (x,a'))) := j.contDiff.comp (hC₂.comp hI₂)
  exact P.contDiff.comp (hD.sub contDiff_const)

/-- Exact side-test score identity, at the actual side position x.
The augmented canonical Hessian term uses the true fixed-observed
program HS derivative, not an operator-norm-to-HS estimate. No
assumption of independence from the observed array is introduced. -/
theorem actual_high_score (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n)
    (P : Program X n) (e : X×A≃X×A) (hpos : ∀ y,(e y).1=y.1)
    (hObs : ∀ y,(e y).2=observedArray P y) (hE : Differentiable ℝ e) (hI' : Differentiable ℝ e.symm)
    (hP : smooth 2 P) (a' : F) (b : Fin m→ℝ)
    (hC : ContDiff ℝ 3 (fullFor r hr e)) (hI : ContDiff ℝ 3 (fullFor r hr e).symm)
    (κ : Kernel X X) [IsMarkovKernel κ] (A₀ J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z) (q : X×X) (z : X) {β ρ : ℝ}
    (hL : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A₀ β)) q)
    (hz : momScore (Function.uncurry (relativeJointLog κ A₀ β)) q=ρ • z) :
    let C := fullFor r hr e
    let D := multiplier r R C b a'
    let v := colArray (fromRows (fun i=>b (label r i))) z
    let W := fun y=>liftField P v (y,input e y (selectArray r a'))
    ‖weightedScore (κ q.1) (hNRoot J hJ (intoN D) q.1) β q.2‖^2 =
      ρ^2*(‖hessianRoot J hJ q.1 z‖^2+
        hsSq (std (I:=Fin d)) ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W q.1)))) := by
  intro C D v W
  have hD : DifferentiableAt ℝ D q.1 :=
    (multiplier_smooth r R C b a' hC hI).differentiable (by norm_num) _
  have h := measured_budget κ A₀ J hJ hPSD D q z hD hL hz
  have hEq : (fun y=>D y z) =
      (fun y=>(scale (assignedRadius r R) (fun k=>(assignedRadius_pos r R k).ne'))
        (dArray C (C.symm (y,a')) (lift b z)-lift b z)) := rfl
  rw [h,hEq]
  rw [(full_native_stack_prices (std (I:=Fin d)) r hr R P e hpos hObs hE hI'
    (hC.differentiable (by norm_num)) hP a' q.1 z b).2]

#print axioms multiplier_smooth
#print axioms actual_high_score
end
end ColdStartV13.VisitNativeF2StackScore
