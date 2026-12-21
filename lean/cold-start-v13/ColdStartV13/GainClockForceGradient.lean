import ColdStartV13.ImplicitRowLinearSplit
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Exact conversion of scalar-force jets to derivatives of its
physical gradient, preserving HS energy. -/
namespace ColdStartV13.GainClockForceGradient
open Finset InnerProductSpace
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates of the Riesz read of a genuine scalar-force jet.
Higher gradient derivatives consume exactly one further scalar jet. -/
theorem iterated_gradient_coordinate (q : V ι→ℝ) {n : ℕ}
    (hq : ContDiff ℝ (n+1:ℕ) q) (w : V ι) (v : Fin n→V ι) (i : ι) :
    iteratedFDeriv ℝ n (gradient q) w v i =
      iteratedFDeriv ℝ (n+1) q w (Fin.snoc v (basisDir i)) := by
  let R := (toDual ℝ (V ι)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : gradient q=R ∘ fderiv ℝ q := rfl
  have hD : ContDiff ℝ n (fderiv ℝ q) := hq.fderiv_right (by simp)
  rw [hR,R.iteratedFDeriv_comp_left hD.contDiffAt le_rfl,iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc,Fin.snoc_last]
  let A := iteratedFDeriv ℝ n (fderiv ℝ q) w v
  change (R A) i=A (basisDir i)
  have hDual : toDual ℝ (V ι) (R A)=A := (toDual ℝ (V ι)).apply_symm_apply A
  have hEq := congrArg (fun B : V ι→L[ℝ]ℝ=>B (basisDir i)) hDual
  change inner ℝ (R A) (basisDir i) = _ at hEq
  simpa [basisDir,EuclideanSpace.inner_single_right] using hEq

/-- Squared Hessian HS of q is *equal* to the directional gradient
derivative energy used in the clock's k=M* grad q. -/
theorem gradient_derivative_hs_eq (q : V ι→ℝ) (hq : ContDiff ℝ 2 q) (w : V ι) :
    (∑ l, ‖fderiv ℝ (gradient q) w (basisDir l)‖^2) =
      energy (fun e : Fin 2→ι => iteratedFDeriv ℝ 2 q w (fun j=>basisDir (e j))) := by
  classical
  let T := fun e : Fin 2→ι => iteratedFDeriv ℝ 2 q w (fun j=>basisDir (e j))
  let E : ι×ι ≃ (Fin 2→ι) := (finTwoArrowEquiv ι).symm
  rw [← energy_reindex E T]
  simp only [energy,Fintype.sum_prod_type,Function.comp_apply]
  apply sum_congr rfl
  intro l _
  rw [← sqrt_energy_eq_norm (fderiv ℝ (gradient q) w (basisDir l)),Real.sq_sqrt (energy_nonneg _)]
  unfold energy
  apply sum_congr rfl
  intro i _
  have h := iterated_gradient_coordinate q (n:=1) hq w (fun _=>basisDir l) i
  rw [iteratedFDeriv_one_apply] at h
  change (fderiv ℝ (gradient q) w (basisDir l) i)^2 = _
  rw [h]
  congr 2
  funext j
  fin_cases j <;> simp [E,finTwoArrowEquiv]
  exact Fin.snoc_last _ _

/-- Exact coordinate read of M* grad q with respect to basisDir. -/
theorem adjoint_gradient_coordinate (M : V ι→L[ℝ]V ι) (q : V ι→ℝ) (w : V ι) (i : ι) :
    M.adjoint (gradient q w) i=fderiv ℝ q w (M (basisDir i)) := by
  calc
    _ = inner ℝ (M.adjoint (gradient q w)) (basisDir i) := by
      simp [basisDir,EuclideanSpace.inner_single_right]
    _ = inner ℝ (gradient q w) (M (basisDir i)) := M.adjoint_inner_left _ _
    _ = _ := by
      have h := congrArg (fun A : V ι→L[ℝ]ℝ => A (M (basisDir i))) (toDual_gradient (𝕜:=ℝ) (f:=q) (x:=w))
      exact h

end
end ColdStartV13.GainClockForceGradient
