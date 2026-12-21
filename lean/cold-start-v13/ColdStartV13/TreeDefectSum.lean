import ColdStartV13.SignedReferenceDefect

/-! Entropy accounting through the actual finite sequence of block
updates. An integrable signed defect suffices at each step; the terms
need not be nonnegative under the nonreference input law. -/
namespace ColdStartV13.TreeDefectSum
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.SignedReferenceDefect
open scoped ENNReal BigOperators MeasureTheory ProbabilityTheory
noncomputable section
variable {X : Type*} [MeasurableSpace X]

theorem tree_defect_telescope (P Q : ℕ→Measure X)
    (hPprob : ∀ k, IsProbabilityMeasure (P k))
    (hQprob : ∀ k, IsProbabilityMeasure (Q k))
    (T : ℕ→X≃ᵐ X) (d : ℕ→X→ℝ)
    (hP : ∀ k, P (k+1) = (P k).map (T k))
    (hQ : ∀ k, (Q k).map (T k) ≪ Q (k+1))
    (hd : ∀ k, (fun x => llr ((Q k).map (T k)) (Q (k+1)) (T k x)) =ᵐ[P k] d k)
    (hI : ∀ k, Integrable (d k) (P k))
    (h0 : klDiv (P 0) (Q 0) ≠ ⊤) (n : ℕ) :
    klDiv (P n) (Q n) ≠ ⊤ ∧
      (klDiv (P n) (Q n)).toReal =
        (klDiv (P 0) (Q 0)).toReal+∑ k ∈ Finset.range n, ∫ x, d k x ∂P k := by
  let : ∀ k, IsProbabilityMeasure (P k) := hPprob
  let : ∀ k, IsProbabilityMeasure (Q k) := hQprob
  induction n with
  | zero =>
    refine ⟨h0,?_⟩
    simp
  | succ n ih =>
    obtain ⟨hA,hIn⟩ := klDiv_ne_top_iff.mp ih.1
    obtain ⟨hFin,hEq⟩ := realized_ref_defect (P n) (Q n) (Q (n+1)) (T n)
      hA (hQ n) hIn (hd n) (hI n)
    rw [hP]
    refine ⟨hFin,?_⟩
    rw [hEq,ih.2,Finset.sum_range_succ,add_assoc]

end
end ColdStartV13.TreeDefectSum

