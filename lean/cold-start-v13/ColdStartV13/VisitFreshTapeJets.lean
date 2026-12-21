import ColdStartV13.ClockTableHessian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
namespace ColdStartV13.VisitFreshTapeJets
open scoped ContDiff
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All quantitative derivatives of the Jacobian in the tape slot are controlled
by the same joint chart one order higher. No ambient dimension factor. -/
theorem tape_jacobian_jet {n : ℕ} (ψ : X×E → E)
    (h : ContDiff ℝ (n+1 : ℕ) ψ) (p : X×E) :
    let D := fun q : X×E => fderiv ℝ (fun u => ψ (q.1,u)) q.2
    ‖iteratedFDeriv ℝ n D p‖ ≤ ‖iteratedFDeriv ℝ (n+1) ψ p‖ := by
  intro D
  let I := ContinuousLinearMap.inr ℝ X E
  let J := (ContinuousLinearMap.compL ℝ E (X×E) E).flip I
  have hI : ‖I‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp [I])
  have hJ : ‖J‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro C
    change ‖C.comp I‖ ≤ _
    exact (C.opNorm_comp_le I).trans ((mul_le_mul_of_nonneg_left hI (norm_nonneg _)).trans_eq (by ring))
  have hd := h.differentiable (by simp : ((n+1 : ℕ) : ℕ∞ω) ≠ 0)
  have he : D = J ∘ fderiv ℝ ψ := by
    funext z
    have hi : HasFDerivAt (fun u : E => (z.1,u)) I z.2 :=
      (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
    exact ((hd z).hasFDerivAt.comp z.2 hi).fderiv
  rw [he,←norm_iteratedFDeriv_fderiv]
  have hf : ContDiff ℝ n (fderiv ℝ ψ) := h.fderiv_right (by norm_cast)
  exact (J.norm_iteratedFDeriv_comp_left hf.contDiffAt le_rfl).trans
    ((mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans_eq (one_mul _))

theorem tape_jacobian_hessian (ψ : X×E→E) (h : ContDiff ℝ 3 ψ) (p : X×E) :
    let D := fun q : X×E => fderiv ℝ (fun u => ψ (q.1,u)) q.2
    ‖fderiv ℝ (fderiv ℝ D) p‖ ≤ ‖iteratedFDeriv ℝ 3 ψ p‖ := by
  intro D
  rw [←norm_iteratedFDeriv_one (fderiv ℝ D),norm_iteratedFDeriv_fderiv]
  exact tape_jacobian_jet (n:=2) ψ h p
#print axioms tape_jacobian_jet
#print axioms tape_jacobian_hessian
end
end ColdStartV13.VisitFreshTapeJets