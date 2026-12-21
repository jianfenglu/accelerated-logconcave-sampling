import ColdStartV13.VisitNativeF2ActualHighScore
import ColdStartV13.VisitNativeF2ActualWindow

namespace ColdStartV13.VisitNativeF2ActualWindow
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitNativeAugmentedTest ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitPositionAugmentedHessian ColdStartV13.VisitNativeF2StackScore
open ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
noncomputable section
variable {m n d : ℕ}
local notation "X" => Space d
local notation "F" => ArraySpace m d
local notation "A" => Array X n

/-- Assemble the physical weighted canonical field pointwise from the
exact score identity and the fixed observed program price. The latter
is supplied by the named original-scheduled fixed_hs theorem. -/
theorem weighted_from_point_price (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n)
    (P : Program X n) (e : X×A≃X×A) (hpos : ∀ y,(e y).1=y.1)
    (hObs : ∀ y,(e y).2=observedArray P y) (hE : Differentiable ℝ e) (hI' : Differentiable ℝ e.symm)
    (hP : smooth 2 P) (a' : F) (b : Fin m→ℝ)
    (hC : ContDiff ℝ 3 (fullFor r hr e)) (hI : ContDiff ℝ 3 (fullFor r hr e).symm)
    (κ : Kernel X X) [IsMarkovKernel κ] (A₀ J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z) (q : X×X) (z : X) {β ρ a D : ℝ}
    (hL : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A₀ β)) q)
    (hz : momScore (Function.uncurry (relativeJointLog κ A₀ β)) q=ρ • z) (hρ : ρ^2≤1)
    (hJbound : fderiv ℝ (fderiv ℝ J) q.1 z z≤a*‖z‖^2) :
    let C := fullFor r hr e
    let T := multiplier r R C b a'
    let v := colArray (fromRows (fun i=>b (label r i))) z
    let W := fun y=>liftField P v (y,input e y (selectArray r a'))
    hsSq (std (I:=Fin d)) ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W q.1)))≤D*‖z‖^2 →
    ‖weightedScore (κ q.1) (hNRoot J hJ (intoN T) q.1) β q.2‖^2≤(a+D)*‖z‖^2 := by
  intro C T v W hW
  have hEq := actual_high_score r hr R P e hpos hObs hE hI' hP a' b hC hI κ A₀ J hJ hPSD q z hL hz
  rw [hEq]
  have hJ' := hessianRoot_inner J hJ hPSD q.1 z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at hJ'
  let V := hsSq (std (I:=Fin d)) ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W q.1)))
  have hV : 0≤V := hs_nonneg (std (I:=Fin d)) _
  change ρ^2*(‖hessianRoot J hJ q.1 z‖^2+V)≤_
  refine (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) hV) hρ).trans ?_
  exact (add_le_add (hJ'.trans_le hJbound) hW).trans_eq (add_mul a D (‖z‖^2)).symm

#print axioms weighted_from_point_price
end
end ColdStartV13.VisitNativeF2ActualWindow
