import ColdStartV13.WeightedRowBochner
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Position adjoint commutes with the actual precision × independent
noise average under a transparent local derivative domination
condition. The integration measure is fixed in the position parameter. -/
namespace ColdStartV13.VisitPositionAdjointAverage

open MeasureTheory Filter Set Real
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.WeightedRowBochner
open scoped ENNReal Topology

noncomputable section
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

set_option maxHeartbeats 180000 in
theorem position_adjoint_average (μ : Measure Ω) (J : V I → ℝ) (i : I)
    (R : V I → Ω → ℝ) (D : V I → Ω → V I →L[ℝ] ℝ) (x : V I)
    {s : Set (V I)} (hs : s ∈ 𝓝 x)
    (hMeas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (R x') μ)
    (hI : Integrable (R x) μ) (hD : AEStronglyMeasurable (D x) μ)
    {b : Ω → ℝ} (hB : Integrable b μ)
    (hDom : ∀ᵐ y ∂μ, ∀ x' ∈ s, ‖D x' y‖ ≤ b y)
    (hDer : ∀ᵐ y ∂μ, ∀ x' ∈ s, HasFDerivAt (fun z => R z y) (D x' y) x') :
    Integrable (fun y => adjoint J i (fun z => R z y) x) μ ∧
    adjoint J i (fun z => ∫ y, R z y ∂μ) x =
      ∫ y, adjoint J i (fun z => R z y) x ∂μ := by
  have hx := mem_of_mem_nhds hs
  have hDI : Integrable (D x) μ := hB.mono' hD (hDom.mono fun y hy => hy x hx)
  have hDA := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hMeas hI hD hDom hB hDer
  have hDi : Integrable (fun y => D x y (basisDir i)) μ :=
    (ContinuousLinearMap.apply ℝ ℝ (basisDir i)).integrable_comp hDI
  have hE : (fun y => partialD i (fun z => R z y) x) =ᵐ[μ] fun y => D x y (basisDir i) := by
    filter_upwards [hDer] with y hy
    unfold partialD
    rw [(hy x hx).fderiv]
  have hPi : Integrable (fun y => partialD i (fun z => R z y) x) μ := hDi.congr hE.symm
  have hA : partialD i (fun z => ∫ y, R z y ∂μ) x =
      ∫ y, partialD i (fun z => R z y) x ∂μ := by
    unfold partialD
    rw [hDA.fderiv,ContinuousLinearMap.integral_apply hDI]
    exact (integral_congr_ae hE).symm
  have hC := hI.const_mul (partialD i J x)
  refine ⟨hC.sub hPi,?_⟩
  change partialD i J x*(∫ y, R x y ∂μ)-partialD i (fun z => ∫ y, R z y ∂μ) x =
    ∫ y, partialD i J x*R x y-partialD i (fun z => R z y) x ∂μ
  rw [hA,integral_sub hC hPi,integral_const_mul]

end
end ColdStartV13.VisitPositionAdjointAverage

open ColdStartV13.VisitPositionAdjointAverage
#print axioms position_adjoint_average
