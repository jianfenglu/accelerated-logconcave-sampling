import ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitStackAuxiliaryBPNativeRelativeLog
open Set MeasureTheory ProbabilityTheory Finset Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
open scoped BigOperators
noncomputable section
variable {d m : ℕ} {I : Type*} [Fintype I]
local notation "X" => Space d
local notation "B" => X×X
local notation "A" => ArraySpace m d

/-- Exact original thermal factor at radius one and the literal
zero-gain defects at all full-tree pairs, composed with one true
native determinant. The same input density f cancels pointwise.
The raw/observed array Gaussians are on the same ambient bank,
and identical complement rows do not contribute. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (x₀ x₁ : X) (a₀ a₁ : A) (e₀ : X≃ᵐX) (b₀ : X)
    (he₀ : DifferentiableAt ℝ e₀ b₀)
    (hi₀ : DifferentiableAt ℝ e₀.symm (e₀ b₀))
    (c : I→X) (r : I→ℝ) (hr : ∀i,0<r i) (e : I→B≃ᵐB) (b : I→B)
    (hE : ∀i,DifferentiableAt ℝ (e i) (b i))
    (hI : ∀i,DifferentiableAt ℝ (e i).symm (e i (b i)))
    (f : ℝ) (hf : 0<f) (D : ℝ)
    (hX : x₁=x₀+t • e₀ b₀)
    (hG : Real.log (stdDensity a₀)-Real.log (stdDensity a₁)=
      (Real.log (gaussianPDF' b₀)-Real.log (gaussianPDF' (e₀ b₀)))+
      ∑i,(Real.log (gaussianPairPDF (b i))-Real.log (gaussianPairPDF (e i (b i)))))
    (hD : D=|(fderiv ℝ e₀.symm (e₀ b₀)).det| * 
      ∏i,|(fderiv ℝ (e i).symm (e i (b i))).det|) :
    let ρ := Real.sqrt (1-t^2)
    let ℓ₀ := chartLog gaussianPDF'
      (fun z=>gaussianPDF' z*forceWeight μ x₀ 1 t ρ z) e₀ (fderiv ℝ e₀) b₀
    let ℓ := fun i=>chartLog gaussianPairPDF
      (fun z=>gaussianPairPDF z*pairForceWeight μ (c i) (r i) 0 0 z) (e i) (fderiv ℝ (e i)) (b i)
    (Real.log (D*f)-Real.log (heat μ ρ x₁*stdDensity a₁))-
      (Real.log f-Real.log (heat μ 1 x₀*stdDensity a₀))=ℓ₀+∑i,ℓ i := by
  intro ρ ℓ₀ ℓ
  have hρ : 0<ρ := Real.sqrt_pos.mpr
    (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  let D₀ := |(fderiv ℝ e₀.symm (e₀ b₀)).det|
  let d := fun i=>|(fderiv ℝ (e i).symm (e i (b i))).det|
  have hD₀ : 0<D₀ := by
    change 0 < |(fderiv ℝ (⇑e₀.symm) (e₀ b₀)).det|
    obtain ⟨hn,hInv⟩ := VisitStackAuxiliaryBPZeroPairRatio.inverse_det e₀ b₀ he₀ hi₀
    rw [hInv]
    exact abs_pos.mpr (inv_ne_zero hn)
  have hd (i : I) : 0<d i := by
    change 0 < |(fderiv ℝ (⇑(e i).symm) (e i (b i))).det|
    obtain ⟨hn,hInv⟩ := VisitStackAuxiliaryBPZeroPairRatio.inverse_det (e i) (b i) (hE i) (hI i)
    rw [hInv]
    exact abs_pos.mpr (inv_ne_zero hn)
  have hdP : 0 < ∏i,d i := Finset.prod_pos (fun i _=>hd i)
  have hdAll : 0<D := hD.symm ▸ mul_pos hD₀ hdP
  have h₀ := root μ x₀ ht e₀ b₀ he₀ hi₀
  change ℓ₀=Real.log D₀+(Real.log (gaussianPDF' b₀)-Real.log (gaussianPDF' (e₀ b₀)))+
    (Real.log (heat μ 1 x₀)-Real.log (heat μ ρ (x₀+t • e₀ b₀))) at h₀
  rw [←hX] at h₀
  have hh (i : I) : ℓ i=Real.log (d i)+Real.log (gaussianPairPDF (b i))-
      Real.log (gaussianPairPDF (e i (b i))) :=
    VisitStackAuxiliaryBPZeroPairRatio.actual μ (c i) (hr i) (e i) (b i) (hE i) (hI i)
  have hx := heat_pos μ (by norm_num : 0<(1:ℝ)) x₀
  have hy := heat_pos μ hρ x₁
  rw [Real.log_mul hdAll.ne' hf.ne',Real.log_mul hy.ne' (stdDensity_pos _).ne',
    Real.log_mul hx.ne' (stdDensity_pos _).ne',show D=D₀*∏i,d i from hD,
    Real.log_mul hD₀.ne' hdP.ne',Real.log_prod (fun i _=>(hd i).ne'),h₀]
  simp_rw [hh]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hG ⊢
  linarith only [hG]

end
end ColdStartV13.VisitStackAuxiliaryBPNativeRelativeLog
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeRelativeLog.actual
