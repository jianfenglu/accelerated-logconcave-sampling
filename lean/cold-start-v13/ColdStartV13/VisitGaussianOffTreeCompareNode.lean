import ColdStartV13.VisitGaussianOffTreeReturnIdentity
import ColdStartV13.VisitGaussianOffTreeRandomResidual

namespace ColdStartV13.VisitGaussianOffTreeCompareNode
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid VisitController
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeEndG
open ColdStartV13.VisitGaussianOffTreeOrbit
open Set Finset MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E × E

/-- Literal selected same-input comparison return off the physical
tree: the original weighted return plus just the fitted-exact correction. -/
def run (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (Ψ : E → ℝ → Z → Z) (x : E) (z : Z) (child : Clock C.p → E) : E :=
  ((∑ i,outputWeight C.p i • child i) - δ⁻¹ • z.2) +
    δ⁻¹ • (fitG C h x z - (Ψ x 1 z).2)

/-- The exact original centered recurrence uses the numerical table
child centers in all Q terms and the physical clock only in its final
spare. Suitable for conditional product-law recursion on the same tape. -/
theorem centered (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (Ψ : E → ℝ → Z → Z) (x : E) (z : Z) (child : Clock C.p → E) :
    run C h Ψ x z child - C.frame.force r x =
      (∑ i,outputWeight C.p i • (child i-forceFit C h x z (outIndex i))) -
        δ⁻¹ • (Ψ x 1 z).2 := by
  have hδ : δ ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le h.speed)
  unfold run
  rw [VisitGaussianOffTreeReturnIdentity.fitted]
  simp only [smul_add,smul_sub,smul_smul,inv_mul_cancel₀ hδ,one_smul,Finset.sum_sub_distrib]
  abel

/-- A post-clock history may retain the exact parent state. This
measurability statement does not assert fresh G* relative to W,G. -/
theorem measurable (C : Data d) {r R δ : ℝ} (h : Valid C r R δ)
    (A : ℝ → ℝ → E → E → E) (φ : E→E≃E) (Ψ : E→ℝ→Z→Z)
    (HG : Genuine C r R δ A φ Ψ)
    {H : Type*} [MeasurableSpace H] (x : H→E) (z : H→Z) (child : Clock C.p → H→E)
    (hx : Measurable x) (hz : Measurable z) (ht : ∀ i,Measurable (child i)) :
    Measurable (fun y=>run C h Ψ (x y) (z y) (fun i=>child i y)) := by
  have hδ : 0<δ := (by norm_num : (0:ℝ)<1/2).trans_le h.speed
  have he : Measurable (fun y=> (Ψ (x y) 1 (z y)).2) :=
    (VisitGaussianOffTreeMeasurableEnd.measurable_end C (radius_pos C h) h.radius_hi
      (ratio_pos C h) h.ratio_hi hδ A φ Ψ HG).comp (hx.prodMk hz)
  have hf : Measurable (fun y=>fitG C h (x y) (z y)) :=
    (VisitGaussianOffTreeRandomResidual.fitted_continuous C h).measurable.comp (hx.prodMk hz)
  have hw : Measurable (fun y=>∑ i,outputWeight C.p i • child i y) :=
    Finset.measurable_sum _ (fun i _=>(ht i).const_smul (outputWeight C.p i))
  exact (hw.sub (hz.snd.const_smul δ⁻¹)).add ((hf.sub he).const_smul δ⁻¹)
end
end ColdStartV13.VisitGaussianOffTreeCompareNode
#print axioms ColdStartV13.VisitGaussianOffTreeCompareNode.centered
#print axioms ColdStartV13.VisitGaussianOffTreeCompareNode.measurable
