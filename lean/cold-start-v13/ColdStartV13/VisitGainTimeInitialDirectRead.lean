import ColdStartV13.VisitReducedTimePairFormula
import ColdStartV13.VisitGainTimeInitialHessian
import ColdStartV13.VisitGainTimeDirectHessian

/-! Close the literal finite direct part of the reduced time column.
The only scalar subtracted is the original native sK_*. The remaining
mixed Hessian is deliberately untouched. -/
namespace ColdStartV13.VisitGainTimeInitialDirectRead
open Set MeasureTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitInitialPureCancellation (Hvec I)
open ColdStartV13.VisitTranslatedReferenceHessian (hess)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitFiniteSparePair (Sdir)
open scoped RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "M" => State d (n+1)

theorem direct (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]ArraySpace (n+1) d) (L : M→ℝ) (y : M) (α s : ℝ)
    (x z Δ h : X)
    (hSpare : ∀i : Fin d,dir L (α • Sdir n i) y=inner ℝ z (basisDir i))
    (hRoot : ∀v : X,dir L (I R v) y=s*inner ℝ z v+inner ℝ h v) :
    let H := VisitGainTimeInitialHessian.matrix C t x
    (∑ i : Fin d,dir L (α • Sdir n i) y*
      (t*hess (prior C) (1-t^2) x (basisDir i) Δ+
        dir L (I R (Hvec (prior C) (1-t^2) x (basisDir i))) y))-
      s*inner ℝ z (H z)=inner ℝ (H z) (t • Δ+h) := by
  intro H
  obtain ⟨hS,hbil,_⟩ := VisitGainTimeInitialHessian.actual C ht x
  change H.IsSymmetric at hS
  have hV (v : X) : Hvec (prior C) (1-t^2) x v=H v := by
    apply ext_inner_right ℝ
    intro w
    change inner ℝ ((toDual ℝ X).symm (-(fderiv ℝ
      (fderiv ℝ (ColdStartV13.FisherHeatPointwise.logDensity (prior C) (1-t^2))) x v))) w=_
    rw [toDual_symm_apply,neg_apply]
    change hess (prior C) (1-t^2) x v w=inner ℝ (H v) w
    exact (hbil v w).symm.trans (hS v w).symm
  have hB (v w : X) : hess (prior C) (1-t^2) x v w=inner ℝ v (H w) :=
    (hbil v w).symm
  simp only [hSpare,hRoot,hV,hB]
  simpa only [EuclideanSpace.basisFun_apply,basisDir,add_assoc] using
    VisitGainTimeDirectHessian.split_basis (EuclideanSpace.basisFun (Fin d) ℝ) H hS z Δ h t s

#print axioms direct
end
end ColdStartV13.VisitGainTimeInitialDirectRead
