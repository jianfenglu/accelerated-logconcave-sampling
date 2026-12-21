import ColdStartV13.PhysicalBlockSkew

/-! The actual block tensor is C¹ when the verified source inverse
axis jet M is C¹. -/
namespace ColdStartV13.PhysicalBlockSkewSmooth
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.PhysicalBlockSkew
open scoped ContDiff InnerProduct
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem blockField_contDiff (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) {n : ℕ∞ω}
    (hM : ContDiff ℝ n M) : ContDiff ℝ n (blockField δ M) := by
  let J := (ContinuousLinearMap.adjoint : (V ι→L[ℝ]V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ]V ι))
  let P := (ContinuousLinearMap.prodL (𝕜:=ℝ) (E:=V ι×V ι) (F:=V ι) (G:=V ι) ℝ)
  let A := fun z : V ι×V ι => (δ • M z.1).comp (ContinuousLinearMap.snd ℝ (V ι) (V ι))
  let B := fun z : V ι×V ι => (-δ • (J (M z.1))).comp (ContinuousLinearMap.fst ℝ (V ι) (V ι))
  have hA : ContDiff ℝ n A := ((hM.comp contDiff_fst).const_smul δ).clm_comp contDiff_const
  have hB : ContDiff ℝ n B := ((J.toContinuousLinearEquiv.contDiff.comp
    (hM.comp contDiff_fst)).const_smul (-δ)).clm_comp contDiff_const
  change ContDiff ℝ n (P ∘ fun z => (A z,B z))
  exact P.contDiff.comp (hA.prodMk hB)

end
end ColdStartV13.PhysicalBlockSkewSmooth
