import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Join the genuine paid zero-reduction state difference to the
chronological FTC without separately bounding the root integral:
the root precision section is L¹ because the length and angle
primitives and the actual paid zero-reduction difference are L¹. -/
namespace ColdStartV13.V0808GainChronologicalZeroRejoin
open Filter MeasureTheory
noncomputable section

theorem actual (μ π : Measure ℝ) [SFinite μ] [SFinite π]
    (J J₀ A P : ℝ×ℝ→ℝ) (F : ℝ→ℝ)
    (iJ : Integrable J (μ.prod π)) (iΔ : Integrable (fun z=>J z-J₀ z) (μ.prod π))
    (hPaid : ∀ᵐ s ∂μ,Integrable (fun p=>P (s,p)) π)
    (hPoint : ∀ᵐ s ∂μ,∀ᵐ p ∂π,J₀ (s,p)-A (s,p)=P (s,p))
    (hAnchor : ∀ᵐ s ∂μ,(∫p,A (s,p) ∂π)=F s) :
    ∀ᵐ s ∂μ,(∫p,J (s,p) ∂π)-F s=
      (∫p,J (s,p)-J₀ (s,p) ∂π)+(∫p,P (s,p) ∂π) := by
  filter_upwards [iJ.prod_right_ae,iΔ.prod_right_ae,hPaid,hPoint,hAnchor] with s hJ hD hP hPt hA
  have hJ₀ : Integrable (fun p=>J₀ (s,p)) π := (hJ.sub hD).congr
    (ae_of_all _ (fun p=>by change J (s,p)-(J (s,p)-J₀ (s,p))=J₀ (s,p);ring))
  have iA : Integrable (fun p=>A (s,p)) π := (hJ₀.sub hP).congr
    (hPt.mono (fun p h=>by change J₀ (s,p)-P (s,p)=A (s,p);linarith only [h]))
  have hDiag : (∫p,P (s,p) ∂π)=(∫p,J₀ (s,p) ∂π)-(∫p,A (s,p) ∂π) := by
    rw [←integral_sub hJ₀ iA]
    exact integral_congr_ae (hPt.mono (fun _ h=>h.symm))
  rw [integral_sub hJ hJ₀,hDiag,hA]
  ring

end
end ColdStartV13.V0808GainChronologicalZeroRejoin
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroRejoin.actual
