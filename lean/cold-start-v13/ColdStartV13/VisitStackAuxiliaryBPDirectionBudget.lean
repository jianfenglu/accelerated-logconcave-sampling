import ColdStartV13.VisitStackAuxiliaryBPTrueRowDifferentialBundle
import ColdStartV13.VisitStackAuxiliaryBPRowVectorTestBundle
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Operator.Prod

namespace ColdStartV13.VisitStackAuxiliaryBPDirectionBudget
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (observed)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput paid_norm)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_norm)
noncomputable section
variable {d : ℕ} {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
local notation "X" => Space d
local notation "B" => X×X

private theorem paid_op {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    ‖(paidInput r : (X×B)→L[ℝ]ColdStartV13.GaussianSobolev.V (Option Bool×Fin d))‖≤3 := by
  let A : (X×B)→L[ℝ]ColdStartV13.GaussianSobolev.V (Option Bool×Fin d) := paidInput r
  change ‖A‖≤3
  refine ContinuousLinearMap.opNorm_le_bound A (by norm_num) (fun v=>?_ )
  have hV : ‖(v.1,r • v.2)‖≤‖v‖ := by
    change max ‖v.1‖ ‖r • v.2‖≤max ‖v.1‖ ‖v.2‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) hr₁)
  exact (paid_norm hr.ne' v).trans (mul_le_mul_of_nonneg_left hV (by norm_num))

private theorem local_op (D : T→L[ℝ]X) (P : T→L[ℝ]B) (hP : ‖P‖≤1)
    {r L R : ℝ} (hr : 0<r) (hr₁ : r≤1) (hDc : ‖D‖≤R*L)
    (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) :
    ‖((paidInput r : (X×B)→L[ℝ]ColdStartV13.GaussianSobolev.V (Option Bool×Fin d))).comp
      ((D.prod P).comp Q)‖≤3*max 1 (R*L) := by
  let A : (X×B)→L[ℝ]ColdStartV13.GaussianSobolev.V (Option Bool×Fin d) := paidInput r
  change ‖A.comp ((D.prod P).comp Q)‖≤_
  have h1 : ‖D.prod P‖≤max 1 (R*L) := by
    rw [ContinuousLinearMap.opNorm_prod]
    change max ‖D‖ ‖P‖≤max 1 (R*L)
    exact max_le (hDc.trans (le_max_right _ _)) (hP.trans (le_max_left _ _))
  have h2 : ‖(D.prod P).comp Q‖≤max 1 (R*L) :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg (D.prod P)) hQ)).trans h1
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (paid_op (d:=d) hr hr₁) h2 (norm_nonneg _) (by norm_num))

/-- The true native observation derivative pays the entering centre
through one inverse of the original state chart, and pays the outgoing
local pair without an inverse radius in the derivative. -/
theorem local_budget (E : T≃T) (c : T→X) (P : T→L[ℝ]B) (hP : ‖P‖≤1)
    (y : T) (hI : DifferentiableAt ℝ E.symm y) (hc : DifferentiableAt ℝ c (E.symm y))
    {r L R : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (hL : ‖fderiv ℝ E.symm y‖≤L) (hR : ‖fderiv ℝ c (E.symm y)‖≤R)
    (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) :
    ‖(paidInput r).comp ((fderiv ℝ (observed E c P) y).comp Q)‖≤3*max 1 (R*L) := by
  let D := (fderiv ℝ c (E.symm y)).comp (fderiv ℝ E.symm y)
  have hD : HasFDerivAt (observed E c P) (D.prod P) y :=
    (hc.hasFDerivAt.comp y hI.hasFDerivAt).prodMk P.hasFDerivAt
  have hDc : ‖D‖≤R*L :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hR hL (norm_nonneg _) ((norm_nonneg _).trans hR))
  rw [hD.fderiv]
  exact local_op D P hP hr hr₁ hDc Q hQ

/-- Actual root test in the same original geometry and same inverse. -/
theorem root_budget (E : T≃T) (c : T→X) (P : T→L[ℝ]X) (hP : ‖P‖≤1)
    (y : T) (hI : DifferentiableAt ℝ E.symm y) (hc : DifferentiableAt ℝ c (E.symm y))
    {L R : ℝ} (hL : ‖fderiv ℝ E.symm y‖≤L) (hR : ‖fderiv ℝ c (E.symm y)‖≤R)
    (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) :
    ‖(twoBlock (ι:=Fin d)).comp ((fderiv ℝ (observed E c P) y).comp Q)‖≤3*max 1 (R*L) := by
  let D := (fderiv ℝ c (E.symm y)).comp (fderiv ℝ E.symm y)
  have hD : HasFDerivAt (observed E c P) (D.prod P) y :=
    (hc.hasFDerivAt.comp y hI.hasFDerivAt).prodMk P.hasFDerivAt
  have hDc : ‖D‖≤R*L :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hR hL (norm_nonneg _) ((norm_nonneg _).trans hR))
  have hB : 0≤max 1 (R*L) := zero_le_one.trans (le_max_left _ _)
  have hdp : ‖D.prod P‖≤max 1 (R*L) := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    change max ‖D v‖ ‖P v‖≤_
    exact max_le ((D.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDc.trans (le_max_right _ _)) (norm_nonneg _)))
      ((P.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hP.trans (le_max_left _ _)) (norm_nonneg _)))
  rw [hD.fderiv]
  have hA := (ContinuousLinearMap.opNorm_comp_le (D.prod P) Q).trans
    (mul_le_mul hdp hQ (norm_nonneg _) hB)
  have hh : ‖(D.prod P).comp Q‖≤max 1 (R*L) := hA.trans_eq (mul_one _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul twoBlock_norm hh (norm_nonneg _) (by norm_num)).trans (by linarith))

end
end ColdStartV13.VisitStackAuxiliaryBPDirectionBudget
#print axioms ColdStartV13.VisitStackAuxiliaryBPDirectionBudget.local_budget
#print axioms ColdStartV13.VisitStackAuxiliaryBPDirectionBudget.root_budget
