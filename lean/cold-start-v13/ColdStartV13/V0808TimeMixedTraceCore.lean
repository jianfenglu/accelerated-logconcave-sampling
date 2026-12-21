import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitInitialMixedCancellation
import ColdStartV13.VisitActualMatrixAdjoint

/-! Exact scalar contraction shared by the original post-adjoint and
native signed lower-tape formulations. This file does not assert the
moving-chart identities; its inputs are only local first derivatives. -/
namespace ColdStartV13.V0808TimeMixedTraceCore
open Finset InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitInitialMixedCancellation (dir_hess)
open ColdStartV13.VisitActualMatrixAdjoint (std)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X →L[ℝ] X
local notation "e" => std (I:=Fin d)

theorem rows (F : Fin d→X) (N Q : Op) :
    (∑ j : Fin d,∑ i : Fin d,inner ℝ (e j) (F i)*
       inner ℝ (e j) (N.adjoint (Q (e i)))) =
      ∑ i : Fin d,inner ℝ (N (F i)) (Q (e i)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : Fin d,inner ℝ (F i) (e j)*
        inner ℝ (e j) (N.adjoint (Q (e i))) := by
      apply Finset.sum_congr rfl
      exact fun j _=>congrArg (fun v : ℝ=>v*inner ℝ (e j) (N.adjoint (Q (e i))))
        (real_inner_comm _ _)
    _ = inner ℝ (F i) (N.adjoint (Q (e i))) :=
      (std (I:=Fin d)).sum_inner_mul_inner (F i) (N.adjoint (Q (e i)))
    _ = _ := ContinuousLinearMap.adjoint_inner_right N (F i) (Q (e i))

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem column (L : Y→ℝ) (hL : ContDiff ℝ 2 L) (Z : Y→X)
    (A S : X→L[ℝ]Y) (N : Op) (y : Y) (hZ : DifferentiableAt ℝ Z y)
    (hScore : ∀ z u,dir L (S u) z=inner ℝ (Z z) u)
    (α κ : ℝ)
    (hColumn : ∀ u,fderiv ℝ Z y (A u)=κ • fderiv ℝ Z y (S (N u)))
    (v u : X) :
    fderiv ℝ (dir L (A u)) y (α • S v)=
      (α*κ)*inner ℝ (N u) (fderiv ℝ Z y (S v)) := by
  have hSwap (a b : Y) : fderiv ℝ (dir L a) y b=fderiv ℝ (dir L b) y a := by
    rw [dir_hess hL,dir_hess hL]
    exact hL.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hD (w : X) (v' : Y) :
      fderiv ℝ (dir L (S w)) y v'=inner ℝ (fderiv ℝ Z y v') w := by
    have hfun : dir L (S w)=(innerSL ℝ w) ∘ Z := by
      funext z
      exact (hScore z w).trans (real_inner_comm _ _)
    have J := ((innerSL ℝ w).hasFDerivAt.comp y hZ.hasFDerivAt).fderiv
    rw [hfun,J,comp_apply]
    change inner ℝ w (fderiv ℝ Z y v')=inner ℝ (fderiv ℝ Z y v') w
    exact (real_inner_comm w (fderiv ℝ Z y v')).symm
  calc
    _ = α*fderiv ℝ (dir L (A u)) y (S v) := by rw [map_smul,smul_eq_mul]
    _ = α*fderiv ℝ (dir L (S v)) y (A u) := by rw [hSwap (A u) (S v)]
    _ = (α*κ)*inner ℝ (fderiv ℝ Z y (S (N u))) v := by
      rw [hD,hColumn,real_inner_smul_left,mul_assoc]
    _ = (α*κ)*fderiv ℝ (dir L (S v)) y (S (N u)) := by rw [hD]
    _ = (α*κ)*fderiv ℝ (dir L (S (N u))) y (S v) := by rw [hSwap (S v) (S (N u))]
    _ = _ := by rw [hD,real_inner_comm (fderiv ℝ Z y (S v)) (N u)]

end
end ColdStartV13.V0808TimeMixedTraceCore
#assert_standard_axioms ColdStartV13.V0808TimeMixedTraceCore.rows
#assert_standard_axioms ColdStartV13.V0808TimeMixedTraceCore.column
