import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Signed reference-defect accounting for actual pushes, including
conditional composition. The integrability of a defect is with respect
to the actual input, not with respect to the incoming reference. -/
namespace ColdStartV13.SignedReferenceDefect
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem llr_ref_trans (P Q R : Measure X)
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite R]
    (hPQ : P ≪ Q) (hQR : Q ≪ R) :
    llr P R =ᵐ[P] llr P Q + llr Q R := by
  filter_upwards [(hPQ.trans hQR).ae_eq (Measure.rnDeriv_mul_rnDeriv (κ:=R) hPQ),
    Measure.rnDeriv_pos hPQ,hPQ (Measure.rnDeriv_lt_top P Q),
    hPQ (Measure.rnDeriv_pos hQR),(hPQ.trans hQR) (Measure.rnDeriv_lt_top Q R)] with x hx hp ht hq hu
  change (P.rnDeriv Q x)*(Q.rnDeriv R x) = P.rnDeriv R x at hx
  change Real.log (P.rnDeriv R x).toReal =
    Real.log (P.rnDeriv Q x).toReal+Real.log (Q.rnDeriv R x).toReal
  rw [← hx,ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hp.ne' ht.ne).ne' (ENNReal.toReal_pos hq.ne' hu.ne).ne']

theorem llr_push_ae (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (T : X ≃ᵐ Y) (hPQ : P ≪ Q) :
    (fun x => llr (P.map T) (Q.map T) (T x)) =ᵐ[P] llr P Q := by
  filter_upwards [hPQ.ae_eq (T.measurableEmbedding.rnDeriv_map P Q)] with x hx
  exact congrArg (fun a : ℝ≥0∞ => Real.log a.toReal) hx

theorem realized_ref_defect (P Q : Measure X) (R : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (T : X ≃ᵐ Y) (hPQ : P ≪ Q) (hQR : Q.map T ≪ R)
    (hI : Integrable (llr P Q) P) {d : X→ℝ}
    (hd : (fun x => llr (Q.map T) R (T x)) =ᵐ[P] d) (hD : Integrable d P) :
    klDiv (P.map T) R ≠ ⊤ ∧
    (klDiv (P.map T) R).toReal = (klDiv P Q).toReal+∫ x, d x ∂P := by
  let : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  have hM := hPQ.map T.measurable
  have hAC := hM.trans hQR
  have hL := llr_ref_trans (P.map T) (Q.map T) R hM hQR
  have hL' := ae_of_ae_map T.measurable.aemeasurable hL
  have hSum : (fun x => llr (P.map T) R (T x)) =ᵐ[P] llr P Q+d := by
    filter_upwards [hL',llr_push_ae P Q T hPQ,hd] with x hx h₁ h₂
    change llr (P.map T) R (T x) = llr P Q x+d x
    rw [hx]
    exact congrArg₂ (· + ·) h₁ h₂
  have hi : Integrable (llr (P.map T) R) (P.map T) :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable T.measurable.aemeasurable).2
      ((hI.add hD).congr hSum.symm)
  refine ⟨klDiv_ne_top hAC hi,?_⟩
  rw [toReal_klDiv hAC hi,toReal_klDiv hPQ hI,probReal_univ,probReal_univ,
    probReal_univ,probReal_univ,add_sub_cancel_right,add_sub_cancel_right,
    integral_map T.measurable.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
    integral_congr_ae hSum]
  exact integral_add hI hD

/-- End-to-end from the exact signed reference-defect identity to any
physical read, when its lifts match the same source and target maps. -/
theorem read_entropy_of_ref_defect {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure X) (R : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (T : X ≃ᵐ Y) (hPQ : P ≪ Q) (hQR : Q.map T ≪ R)
    (hI : Integrable (llr P Q) P) {d : X→ℝ}
    (hd : (fun x => llr (Q.map T) R (T x)) =ᵐ[P] d) (hD : Integrable d P)
    (f : Y→Z) (hf : Measurable f) :
    klDiv ((P.map T).map f) (R.map f) ≠ ⊤ ∧
    (klDiv ((P.map T).map f) (R.map f)).toReal ≤ (klDiv P Q).toReal+∫ x, d x ∂P := by
  let : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).2 inferInstance
  have h := klDiv_map_le (P.map T) R hf
  obtain ⟨hFin,hEq⟩ := realized_ref_defect P Q R T hPQ hQR hI hd hD
  exact ⟨ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr hFin)),
    (ENNReal.toReal_mono hFin h).trans_eq hEq⟩

end
end ColdStartV13.SignedReferenceDefect

