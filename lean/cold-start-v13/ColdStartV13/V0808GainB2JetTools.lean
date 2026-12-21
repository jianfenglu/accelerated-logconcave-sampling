import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackBlockEnergySplit
import ColdStartV13.VisitStackLocalBankMatch
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Shared radius-preserving tested Frechet transport. Adapted from the pinned native sources at 0624dece. -/
namespace ColdStartV13.V0808GainB2JetTools.ProjectedJet
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitStackLocalBankMatch
open scoped ContDiff
noncomputable section
variable {X Y Z V₀ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]

/-- Passing a genuine fixed test through a linear row read
commutes with differentiating its velocity field along ψ. -/
theorem post_row (Q : Z→L[ℝ]V₀) (f : Y→Z) (hf : ContDiff ℝ 2 f) (w : Y)
    (ψ : X→Y) (x : X) (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y=>fderiv ℝ (Q∘f) (ψ y) w) x =
      Q.comp (fderiv ℝ (fun y=>fderiv ℝ f (ψ y) w) x) := by
  have hd := hf.differentiable (by norm_num)
  have hEq : (fun y=>fderiv ℝ (Q∘f) (ψ y) w)=(fun y=>Q (fderiv ℝ f (ψ y) w)) := by
    funext y
    exact DFunLike.congr_fun
      ((Q.hasFDerivAt.comp (ψ y) (hd (ψ y)).hasFDerivAt).fderiv) w
  rw [hEq]
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hprobe : DifferentiableAt ℝ (fun y=>fderiv ℝ f (ψ y) w) x := by
    have hc := ((hh.differentiable one_ne_zero (ψ x)).comp x hψ)
    exact ((ContinuousLinearMap.apply ℝ Z w).differentiableAt.comp x hc)
  exact (Q.hasFDerivAt.comp x hprobe.hasFDerivAt).fderiv

variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [Fintype I] {d : ℕ}

/-- The auxiliary padded output placement is an isometry for
the tested energy, including the actual physical radius. -/
theorem padded_hs (e : OrthonormalBasis I ℝ U) (b : Option Bool)
    (r : ℝ) (D : U→L[ℝ]V (Fin d)) :
    hsSq e (r • ((includeBlock b).comp D))=hsSq e (r • D) := by
  unfold hsSq
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply,comp_apply,norm_smul,includeBlock_norm]

theorem scale_hs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : OrthonormalBasis I ℝ U) (r : ℝ) (D : U→L[ℝ]H) :
    hsSq e (r • D)=r^2*hsSq e D := by
  unfold hsSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

#print axioms post_row
#print axioms padded_hs
end
end ColdStartV13.V0808GainB2JetTools.ProjectedJet

namespace ColdStartV13.V0808GainB2JetTools.ProbeNorm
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
end ColdStartV13.V0808GainB2JetTools.ProbeNorm


#assert_standard_axioms ColdStartV13.V0808GainB2JetTools.ProjectedJet.post_row
#assert_standard_axioms ColdStartV13.V0808GainB2JetTools.ProjectedJet.padded_hs
#assert_standard_axioms ColdStartV13.V0808GainB2JetTools.ProbeNorm.probe_fst_norm
#assert_standard_axioms ColdStartV13.V0808GainB2JetTools.ProbeNorm.probe_snd_norm
