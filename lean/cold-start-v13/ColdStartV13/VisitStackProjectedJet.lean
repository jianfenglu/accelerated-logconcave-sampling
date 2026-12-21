import ColdStartV13.VisitStackBlockEnergySplit
import ColdStartV13.VisitStackLocalBankMatch

namespace ColdStartV13.VisitStackProjectedJet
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
end ColdStartV13.VisitStackProjectedJet
