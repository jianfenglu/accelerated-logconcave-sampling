import ColdStartV13.VisitInitialSpareInvariance
import ColdStartV13.VisitInitialPureCancellation
namespace ColdStartV13.VisitInitialMixedCancellation
open ColdStartV13.VisitRelativePairAdjoint ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitInitialSpareInvariance ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialPureCancellation ColdStartV13.VisitNativeTraceRead
noncomputable section
set_option maxHeartbeats 800000
theorem dir_hess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E→ℝ} (hL : ContDiff ℝ 2 L) (x u v : E) :
    fderiv ℝ (dir L u) x v = fderiv ℝ (fderiv ℝ L) x v u := by
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  exact congrArg (fun B : E→L[ℝ]ℝ=>B v)
    (ev.hasFDerivAt.comp x ((hL.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt).fderiv
theorem mixed {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) (j : Fin n)
    (L : State d n→ℝ) (hL : ContDiff ℝ 2 L) (Δ : State d n→Space d) (hΔ : Differentiable ℝ Δ)
    (hSp : ∀x v, Δ (x+atom j v)=Δ x) (a : ℝ) (x : State d n) (e : Space d) :
    let V := fun y=>I R (Δ y)
    let u : State d n := (e,0)
    let lam := a • atom j e
    bil L V u lam x + bil L V lam u x =
      fderiv ℝ (dir L (I R (fderiv ℝ Δ x u))) x lam := by
  intro V u lam
  have hV : Differentiable ℝ V := (I R).differentiable.comp hΔ
  have hShift : ∀z v,V (z+atom j v)=V z := fun z v=>congrArg (I R) (hSp z v)
  have hv : fderiv ℝ V x lam=0 := by
    rw [show lam=atom j (a • e) from (map_smul (atom j) a e).symm]
    exact derivative_zero V hV j hShift x (a • e)
  have hh : fderiv ℝ V x u=I R (fderiv ℝ Δ x u) := congrArg (fun T : State d n→L[ℝ]State d n=>T u)
    ((I R).hasFDerivAt.comp x (hΔ x).hasFDerivAt).fderiv
  unfold bil
  rw [hv,map_zero,add_zero,hh,dir_hess hL,dir_hess hL]
  exact hL.contDiffAt.isSymmSndFDerivAt (by simp) _ _
end
end ColdStartV13.VisitInitialMixedCancellation
#print axioms ColdStartV13.VisitInitialMixedCancellation.mixed
