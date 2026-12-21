import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ColdStartV13.VisitStackProbeNorm
open ContinuousLinearMap
noncomputable section
variable {X A B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem probe_fst_norm (ψ : X→A×B) (x : X) (hψ : DifferentiableAt ℝ ψ x) :
    ‖fderiv ℝ (fun t=>(ψ t).1) x‖≤‖fderiv ℝ ψ x‖ := by
  have hx := ((ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  change fderiv ℝ (fun t=>(ψ t).1) x=
    (ContinuousLinearMap.fst ℝ A B).comp (fderiv ℝ ψ x) at hx
  rw [hx]
  have hP : ‖ContinuousLinearMap.fst ℝ A B‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    change ‖y.1‖≤1*‖y‖
    simpa only [one_mul] using norm_fst_le y
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _))

theorem probe_snd_norm (ψ : X→A×B) (x : X) (hψ : DifferentiableAt ℝ ψ x) :
    ‖fderiv ℝ (fun t=>(ψ t).2) x‖≤‖fderiv ℝ ψ x‖ := by
  have hx := ((ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp x hψ.hasFDerivAt).fderiv
  change fderiv ℝ (fun t=>(ψ t).2) x=
    (ContinuousLinearMap.snd ℝ A B).comp (fderiv ℝ ψ x) at hx
  rw [hx]
  have hP : ‖ContinuousLinearMap.snd ℝ A B‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    change ‖y.2‖≤1*‖y‖
    simpa only [one_mul] using norm_snd_le y
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq (one_mul _))

#print axioms probe_fst_norm
#print axioms probe_snd_norm
end
end ColdStartV13.VisitStackProbeNorm
