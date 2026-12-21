import ColdStartV13.ScoreAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ColdStartV13.StandardAxiomAudit

/-! Integration of the signed pairing follows from the actual sharp
sandwich; Bochner's total integral is never used to cancel a nonintegrable
term. -/
namespace ColdStartV13.V0106SharpLinear
open MeasureTheory Filter ColdStartV13.ScoreAlgebra
noncomputable section
variable {S : Type*} [MeasurableSpace S]

theorem average (μ : Measure S) {α : ℝ} (hα : α≠0) (H X K R C : S→ℝ)
    (hiH : Integrable H μ) (hiR : Integrable R μ)
    (hm : AEStronglyMeasurable (fun s=>sharp (H s) (R s) α (C s)) μ)
    (h : ∀ᵐ s ∂μ, 0≤X s ∧ 0≤K s ∧ 0≤R s ∧ H s=X s+K s ∧
      (K s+R s)/4≤sharp (H s) (R s) α (C s)-X s ∧
       sharp (H s) (R s) α (C s)-X s≤2*(K s+R s)) :
    Integrable C μ ∧ Integrable (fun s=>sharp (H s) (R s) α (C s)) μ ∧
      (∫s,sharp (H s) (R s) α (C s) ∂μ) =
        sharp (∫s,H s ∂μ) (∫s,R s ∂μ) α (∫s,C s ∂μ) := by
  let S' := fun s=>sharp (H s) (R s) α (C s)
  have hiS : Integrable S' μ := ((hiH.add hiR).const_mul 2).mono' hm (by
    filter_upwards [h] with s hs
    rcases hs with ⟨hx,hk,hr,hh,hl,hu⟩
    change ‖sharp (H s) (R s) α (C s)‖≤_
    rw [Real.norm_of_nonneg (by linarith only [hl,hx,hk,hr])]
    change sharp (H s) (R s) α (C s)≤2*(H s+R s)
    linarith only [hu,hh,hx])
  have hiC : Integrable C μ := ((((hiH.add (hiR.div_const 2)).sub hiS).const_mul α⁻¹)).congr (by
    filter_upwards with s
    change α⁻¹*(H s+R s/2-sharp (H s) (R s) α (C s))=C s
    rw [sharp]
    field_simp
    ring)
  refine ⟨hiC,hiS,?_⟩
  unfold sharp
  have hA : Integrable (fun s=>H s+R s/2) μ := hiH.add (hiR.div_const 2)
  have hD : Integrable (fun s=>R s/2) μ := hiR.div_const 2
  have hC : Integrable (fun s=>α*C s) μ := hiC.const_mul α
  rw [integral_sub hA hC,integral_add hiH hD,integral_div,integral_const_mul]

end
end ColdStartV13.V0106SharpLinear
#assert_standard_axioms ColdStartV13.V0106SharpLinear.average
