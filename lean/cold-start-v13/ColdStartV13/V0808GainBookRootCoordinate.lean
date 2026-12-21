import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
import ColdStartV13.VisitStackBookLagAssembly

/-! Thin root-only slice of the exact Book mark. This avoids importing
any signed-grid material when checking a genuine initial root. -/
namespace ColdStartV13.V0808GainBookRootCoordinate
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackPaidLagPacking (root_test)
open ColdStartV13.VisitStackScaledReadRows (takeRead ReadIdx)
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-! Root inversion from the stock V0808GainGridBookMarkedProjection,
retained here alone to avoid its cold signed-grid import. -/
private def rootWeight : Program X 0→ℝ
  | .root t _ => t

/-- The two root tags of the same universal Book family. The literal
root chart and time are read back from the exact indexed witnesses.
This is pointwise mark identity, not a claimed root moment estimate. -/
theorem marked_root (μ : Measure X) {R : Radii 0} {P : Program X 0}
    {e : Tape X 0≃Tape X 0} {j : Fin (0+1)→Tape X 0→ℝ}
    {y : Tape X 0} {q : Tape X 0→L[ℝ]ℝ} {M : ReadIdx 0→X}
    (hM : Marked μ R P e j y q M) (t : ℝ) (f : X×X→X) (θ : X→X≃ᵐX)
    (hP : P=Program.root t f)
    (hE : e=extend (Equiv.refl X) id (fun x=>(θ x).toEquiv)) (b : Bool) :
    M b=rootPaid (mark (fun x=>(θ x).toEquiv) (rootLog μ t θ)
      ((VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)).symm y)
      (q.comp (ContinuousLinearMap.inr ℝ X X))) b := by
  cases hM with
  | root t₀ f₀ θ₀ y₀ q₀ =>
    have ht : t₀=t := congrArg (rootWeight (d:=d)) hP
    have hθ : θ₀=θ := by
      funext x
      apply MeasurableEquiv.ext
      funext w
      exact congrArg (fun c : (Tape X 0)≃(Tape X 0)=>(c (x,w)).2) hE
    subst t₀
    subst θ₀
    rfl


private theorem root_coordinate (g : (X×X)→L[ℝ]ℝ) (k : Bool×Fin d) :
    g (VisitCoefficientInitialPiolaLift.split (basisDir k))=rootPaid g k.1 k.2 := by
  rcases k with ⟨b,k⟩
  cases b
  · have hSplit : VisitCoefficientInitialPiolaLift.split (basisDir ((false,k):Bool×Fin d)) =
        ((basisDir k : X),0) := by
      simp [VisitCoefficientInitialPiolaLift.split,projectBlock_basis]
    rw [hSplit]
    have ht := (root_test g ((basisDir k : X),0)).symm
    rw [Fintype.sum_bool] at ht
    change g (basisDir k,0)=⟪rootPaid g true,(0:X)⟫_ℝ+
      ⟪rootPaid g false,(basisDir k:X)⟫_ℝ at ht
    simpa [basisDir,EuclideanSpace.inner_single_right] using ht
  · have hSplit : VisitCoefficientInitialPiolaLift.split (basisDir ((true,k):Bool×Fin d)) =
        (0,(basisDir k : X)) := by
      simp [VisitCoefficientInitialPiolaLift.split,projectBlock_basis]
    rw [hSplit]
    have ht := (root_test g (0,(basisDir k : X))).symm
    rw [Fintype.sum_bool] at ht
    change g (0,basisDir k)=⟪rootPaid g true,(basisDir k:X)⟫_ℝ+
      ⟪rootPaid g false,(0:X)⟫_ℝ at ht
    simpa [basisDir,EuclideanSpace.inner_single_right] using ht

/-- For the allocated exact root time, the marked Book's two
coordinate squares are the original coefficient-one root lag cost. -/
theorem root (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (y : X×X) (Q : X→L[ℝ]ℝ) :
    (∑ b : Bool,‖rootPaid (mark (fun x=>(θ x).toEquiv)
      (rootLog (gibbs (scaledPotential C.U C.a)) t θ) y Q) b‖^2)=
    ‖VisitStackAuxiliaryCompactCoefficientRoot.rootVec C t θ y Q‖^2 := by
  let g := mark (fun x=>(θ x).toEquiv) (rootLog (gibbs (scaledPotential C.U C.a)) t θ) y Q
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun a : ℝ=>a^2)
  change rootPaid g b k=VisitStackAuxiliaryCompactCoefficientRoot.rootScalar C t θ y Q (b,k)
  rw [←root_coordinate g (b,k)]
  let v := VisitCoefficientInitialPiolaLift.split (basisDir (b,k))
  let L := VisitFreshOutputEnergy.liftMap (fun z : X×X=>θ z.1 z.2) y
  let A := (fderiv ℝ (VisitCoefficientInitialNativeLag.logChart C t θ) y).comp L
  change (A+Q.comp ((ContinuousLinearMap.snd ℝ X X).comp L-ContinuousLinearMap.snd ℝ X X)) v =
    A v+Q ((L v).2-v.2)
  rfl

#assert_standard_axioms ColdStartV13.V0808GainBookRootCoordinate.root
#assert_standard_axioms ColdStartV13.V0808GainBookRootCoordinate.marked_root
end
end ColdStartV13.V0808GainBookRootCoordinate
