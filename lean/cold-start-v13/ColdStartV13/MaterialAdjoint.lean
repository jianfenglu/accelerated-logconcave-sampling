import ColdStartV13.GainVariationAlgebra
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Material differentiation of the tested adjoint identity in
Lagrangian coordinates. The transported test stays fixed along
characteristics; its differential varies by the inverse-flow ODE. -/

open MeasureTheory Set Filter
open scoped Topology

namespace ColdStartV13.MaterialAdjoint

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

private local instance : NormedAddCommGroup (X→L[ℝ]X) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X→L[ℝ]X) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace X] in
theorem advected_test_row_derivative
    (ψ : ℝ → X → ℝ) (ψ₀ : X → ℝ) (Y : ℝ → X → X) (J : ℝ→X→L[ℝ]X)
    (N : ℝ→X) (C : X→L[ℝ]X) (N' : X) (z : X) (t₀ : ℝ)
    (hψ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (ψ t) (Y t z))
    (hY : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ (Y t) z)
    (hPres : ∀ᶠ t in 𝓝 t₀, ψ t ∘ Y t = ψ₀)
    (hInv : ∀ᶠ t in 𝓝 t₀, (fderiv ℝ (Y t) z).comp (J t) = ContinuousLinearMap.id ℝ X)
    (hJ : HasDerivAt J (-((J t₀).comp C)) t₀)
    (hN : HasDerivAt N N' t₀) :
    HasDerivAt (fun t => fderiv ℝ (ψ t) (Y t z) (N t))
      (fderiv ℝ (ψ t₀) (Y t₀ z) (N' - C (N t₀))) t₀ := by
  let L := fderiv ℝ ψ₀ z
  have htest : ∀ᶠ t in 𝓝 t₀, fderiv ℝ (ψ t) (Y t z) = L.comp (J t) := by
    filter_upwards [hψ,hY,hPres,hInv] with t h₁ h₂ h₃ h₄
    have hC := (h₁.hasFDerivAt.comp z h₂.hasFDerivAt).fderiv
    rw [h₃] at hC
    rw [show L = (fderiv ℝ (ψ t) (Y t z)).comp (fderiv ℝ (Y t) z) from hC,
      ContinuousLinearMap.comp_assoc,h₄,ContinuousLinearMap.comp_id]
  have hg := (hasDerivAt_const t₀ L).clm_comp hJ
  have hcomp := hg.clm_apply hN
  have hpoint : fderiv ℝ (ψ t₀) (Y t₀ z) = L.comp (J t₀) := htest.self_of_nhds
  have hsame : ∀ᶠ t in 𝓝 t₀, fderiv ℝ (ψ t) (Y t z) (N t) = (L.comp (J t)) (N t) := by
    filter_upwards [htest] with t ht using congrArg (fun K : X→L[ℝ]ℝ => K (N t)) ht
  refine (hcomp.congr_of_eventuallyEq hsame).congr_deriv ?_
  rw [hpoint]
  simp [map_sub]
  ring

/-- Second identity in v13 Eq. (transport-adjoint) tested in Lagrangian
coordinates. `Y t` transports the fixed law, `N t z` and `R t z` are
evaluated on that moving trajectory, and `C t z = D w_t(Y_t(z))`.
The inverse-variation ODE is the ordinary one for the given flow.
Uniform derivative envelopes justify both differentiations under the
integral. The row correction is exactly `N' - C N`; recombining row
adjoints gives the manuscript's `𝔇N - N(Dw)^T`. -/
theorem material_adjoint_row (ν : Measure X)
    (ψ : ℝ → X → ℝ) (ψ₀ : X → ℝ) (Y : ℝ → X → X)
    (J : ℝ → X → X→L[ℝ]X) (N N' : ℝ→X→X) (C : ℝ→X→X→L[ℝ]X)
    (R R' : ℝ→X→ℝ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hψ : ∀ t ∈ Ioo a b, ∀ z, DifferentiableAt ℝ (ψ t) (Y t z))
    (hY : ∀ t ∈ Ioo a b, ∀ z, DifferentiableAt ℝ (Y t) z)
    (hPres : ∀ t ∈ Ioo a b, ψ t ∘ Y t = ψ₀)
    (hInv : ∀ t ∈ Ioo a b, ∀ z, (fderiv ℝ (Y t) z).comp (J t z) = ContinuousLinearMap.id ℝ X)
    (hJ : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => J s z) (-((J t z).comp (C t z))) t)
    (hN : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => N s z) (N' t z) t)
    (hR : ∀ t ∈ Ioo a b, ∀ z, HasDerivAt (fun s => R s z) (R' t z) t)
    (A B : X→ℝ) (hA : Integrable A ν) (hB : Integrable B ν)
    (hInt1 : Integrable (fun z => ψ₀ z * R t₀ z) ν)
    (hInt2 : Integrable (fun z => fderiv ℝ (ψ t₀) (Y t₀ z) (N t₀ z)) ν)
    (hMeas1 : ∀ t ∈ Ioo a b, AEStronglyMeasurable (fun z => ψ₀ z * R t z) ν)
    (hMeas2 : ∀ t ∈ Ioo a b, AEStronglyMeasurable (fun z => fderiv ℝ (ψ t) (Y t z) (N t z)) ν)
    (hMeas1' : AEStronglyMeasurable (fun z => ψ₀ z * R' t₀ z) ν)
    (hMeas2' : AEStronglyMeasurable
      (fun z => fderiv ℝ (ψ t₀) (Y t₀ z) (N' t₀ z - C t₀ z (N t₀ z))) ν)
    (hBound1 : ∀ᵐ z ∂ν, ∀ t ∈ Ioo a b, ‖ψ₀ z * R' t z‖ ≤ A z)
    (hBound2 : ∀ᵐ z ∂ν, ∀ t ∈ Ioo a b, ‖fderiv ℝ (ψ t) (Y t z) (N' t z-C t z (N t z))‖ ≤ B z)
    (hAdj : ∀ t ∈ Ioo a b, (∫ z, ψ₀ z * R t z ∂ν) =
      ∫ z, fderiv ℝ (ψ t) (Y t z) (N t z) ∂ν) :
    (∫ z, ψ₀ z * R' t₀ z ∂ν) =
      ∫ z, fderiv ℝ (ψ t₀) (Y t₀ z) (N' t₀ z - C t₀ z (N t₀ z)) ∂ν := by
  have hNH : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hL := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNH
    (Filter.mem_of_superset hNH hMeas1) hInt1 hMeas1' hBound1 hA
    (ae_of_all _ (fun z t ht => (hR t ht z).const_mul (ψ₀ z)))).2
  have hK (z : X) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => fderiv ℝ (ψ s) (Y s z) (N s z))
        (fderiv ℝ (ψ t) (Y t z) (N' t z-C t z (N t z))) t := by
    have hNT : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    exact advected_test_row_derivative ψ ψ₀ Y (fun s => J s z) (fun s => N s z)
      (C t z) (N' t z) z t (Filter.mem_of_superset hNT (fun s hs => hψ s hs z)) (Filter.mem_of_superset hNT (fun s hs => hY s hs z))
      (Filter.mem_of_superset hNT hPres) (Filter.mem_of_superset hNT (fun s hs => hInv s hs z)) (hJ t ht z) (hN t ht z)
  have hRight := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNH
    (Filter.mem_of_superset hNH hMeas2) hInt2 hMeas2' hBound2 hB (ae_of_all _ hK)).2
  exact hL.unique (hRight.congr_of_eventuallyEq (Filter.mem_of_superset hNH hAdj))

end
end ColdStartV13.MaterialAdjoint
