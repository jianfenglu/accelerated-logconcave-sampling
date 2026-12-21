import ColdStartV13.RandomLengthDisintegration
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent actual length law when a scalar history grows by one
coordinate. This is the genuine conditional law of the manuscript clock. -/
namespace ColdStartV13.KineticLengthHistoryLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.RandomLengthDisintegration ColdStartV13.PhysicalLengthReplay
open ColdStartV13.VisitOuterArithmetic
open scoped ProbabilityTheory MeasureTheory
noncomputable section

def lengthScalarLaw : Measure ℝ :=
  lengthPairLaw.map (fun z => sampleLength (1/16) z.1 z.2)

instance lengthScalarLaw_probability : IsProbabilityMeasure lengthScalarLaw :=
  (Measure.isProbabilityMeasure_map_iff (by
      have h : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by unfold sampleLength; fun_prop
      exact h.aemeasurable)).mpr inferInstance

def appendScalar (j : ℕ) (z : (Fin j→ℝ)×ℝ) : Fin (j+1)→ℝ := Fin.snoc z.1 z.2

/-- Splitting off precisely the current scalar length realizes the product
of past scalar history and an independent source length. -/
theorem splitLength_measurePreserving (j : ℕ) :
    MeasurePreserving (fun h : Fin (j+1)→ℝ => ((fun i : Fin j => h i.castSucc),h (Fin.last j)))
      (pastLaw (j+1)) ((pastLaw j).prod lengthScalarLaw) := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) (Fin.last j)
  let S := (MeasurableEquiv.prodComm : ℝ × (Fin j→ℝ) ≃ᵐ (Fin j→ℝ)×ℝ)
  have hA : MeasurePreserving A (pastLaw (j+1)) (lengthScalarLaw.prod (pastLaw j)) := by
    rw [pastLaw_pi,pastLaw_pi]
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => lengthScalarLaw) (Fin.last j)
  have hS : MeasurePreserving S (lengthScalarLaw.prod (pastLaw j)) ((pastLaw j).prod lengthScalarLaw) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hEq : (fun h : Fin (j+1)→ℝ => ((fun i : Fin j => h i.castSucc),h (Fin.last j))) = S ∘ A := by
    funext h
    change ((fun i : Fin j => h i.castSucc),h (Fin.last j)) =
      ((fun i => h ((Fin.last j).succAbove i)),h (Fin.last j))
    rw [Fin.succAbove_last]
  rw [hEq]
  exact hS.comp hA

theorem appendScalar_measurePreserving (j : ℕ) :
    MeasurePreserving (appendScalar j) ((pastLaw j).prod lengthScalarLaw) (pastLaw (j+1)) := by
  let A := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) (Fin.last j)
  let S := (MeasurableEquiv.prodComm : ℝ × (Fin j→ℝ) ≃ᵐ (Fin j→ℝ)×ℝ)
  let I := A.trans S
  have iEq : (I : (Fin (j+1)→ℝ)→(Fin j→ℝ)×ℝ) =
      fun h => ((fun i : Fin j => h i.castSucc),h (Fin.last j)) := by
    funext h
    change ((fun i : Fin j => h ((Fin.last j).succAbove i)),h (Fin.last j)) = _
    rw [Fin.succAbove_last]
  have hI : MeasurePreserving I (pastLaw (j+1)) ((pastLaw j).prod lengthScalarLaw) := by
    rw [iEq]
    exact splitLength_measurePreserving j
  have hEq : appendScalar j = I.symm := by
    funext x
    apply I.injective
    rw [MeasurableEquiv.apply_symm_apply]
    rw [iEq]
    simp [appendScalar]
  rw [hEq]
  exact hI.symm I

/-- Fubini with the actual fresh source length, no product-history
assumption separate from the independent Gaussian tape. -/
theorem integral_actual_length_history (j : ℕ) {f : (Fin (j+1)→ℝ)→ℝ}
    (hf : Integrable f (pastLaw (j+1))) :
    (∫ h, f h ∂(pastLaw (j+1))) =
      ∫ h, ∫ s, f (Fin.snoc h s) ∂lengthScalarLaw ∂(pastLaw j) := by
  have h := appendScalar_measurePreserving j
  have ha : AEStronglyMeasurable f (((pastLaw j).prod lengthScalarLaw).map (appendScalar j)) :=
    h.map_eq.symm ▸ hf.aestronglyMeasurable
  have hm := integral_map h.measurable.aemeasurable ha
  have hI : Integrable (f ∘ appendScalar j) ((pastLaw j).prod lengthScalarLaw) :=
    (integrable_map_measure ha h.measurable.aemeasurable).1 (h.map_eq.symm ▸ hf)
  rw [h.map_eq] at hm
  exact hm.trans (integral_prod _ hI)

end
end ColdStartV13.KineticLengthHistoryLaw

#print axioms ColdStartV13.KineticLengthHistoryLaw.appendScalar_measurePreserving
#print axioms ColdStartV13.KineticLengthHistoryLaw.integral_actual_length_history
