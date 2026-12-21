import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace ColdStartV13.VisitAdjointClockSymmetry

open ContinuousLinearMap InnerProductSpace MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Gradient MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
local notation "Op" => (E →L[ℝ] E)

theorem integral_symmetric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : Ω → Op) (hQ : Integrable Q μ) (hS : ∀ᵐ w ∂μ, (Q w).IsSymmetric) :
    (∫ w, Q w ∂μ).IsSymmetric := by
  intro u v
  change ⟪(∫ w, Q w ∂μ) u,v⟫_ℝ = ⟪u,(∫ w, Q w ∂μ) v⟫_ℝ
  let A : Op →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E u)
  let B : Op →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E v)
  rw [show ⟪(∫ w, Q w ∂μ) u,v⟫_ℝ = ⟪v,(∫ w, Q w ∂μ) u⟫_ℝ from real_inner_comm _ _]
  change A (∫ w, Q w ∂μ) = B (∫ w, Q w ∂μ)
  rw [← A.integral_comp_comm hQ, ← B.integral_comp_comm hQ]
  apply integral_congr_ae
  filter_upwards [hS] with w hw
  exact (real_inner_comm _ _).trans (hw u v)

theorem gradientDerivative_symmetric (f : E → ℝ) (hF : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).IsSymmetric := by
  let D : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearMap
  have h := (D.hasFDerivAt.comp x
    (((hF.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt)).fderiv
  change fderiv ℝ (gradient f) x = _ at h
  intro u v
  change ⟪fderiv ℝ (gradient f) x u,v⟫_ℝ = ⟪u,fderiv ℝ (gradient f) x v⟫_ℝ
  rw [h]
  have ht (p q : E) : ⟪(D.comp (fderiv ℝ (fderiv ℝ f) x)) p,q⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) x p q := toDual_symm_apply
  calc
    _ = fderiv ℝ (fderiv ℝ f) x u v := ht u v
    _ = fderiv ℝ (fderiv ℝ f) x v u :=
      (hF.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) u v
    _ = _ := (ht v u).symm.trans (real_inner_comm _ _)

end
end ColdStartV13.VisitAdjointClockSymmetry

