import ColdStartV13.VisitTerminalRoughGaussianAnchor

namespace ColdStartV13.VisitTerminalRoughOriginalOrigins
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitController (firstRoot firstRoot_interior rootIndices)
open ColdStartV13.VisitTerminalRoughGaussianAnchor (localCost initialCost)
open scoped ENNReal ProbabilityTheory
noncomputable section

/-- One selected absolute threshold supplies the genuine original fresh
root and every local lag origin, with no assumption that the terminal
chart has a nonempty set of local labels. -/
theorem selected :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A→
      ∀ (u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
      (ζ : Reduction C.p C.H) (s : ℝ) {t p : ℝ}, t∈Icc (0:ℝ) (1/2)→10≤p→
      initialCost C t Λ≤1 ∧
      ∀ (i:Root C.p) (a:Prefix C.p C.H) (term:Bool),localCost C u Λ i a term ζ s p≤1 := by
  obtain ⟨Amin,hAmin⟩ := VisitTerminalRoughGaussianAnchor.selected
  refine ⟨Amin,?_⟩
  intro d C hA u Λ _ ζ s t p ht hp
  let i : Root C.p := ⟨firstRoot C.p,by
    unfold rootIndices
    exact List.mem_filter.mpr ⟨by simp,decide_eq_true (firstRoot_interior C.p1)⟩⟩
  let a₀ : Fin (C.H-1) := ⟨0,by
    have hh := C.k16
    unfold Data.H
    omega⟩
  let a : Prefix C.p C.H := ⟨a₀,Fin.elim0⟩
  exact ⟨(hAmin C hA u Λ i a false ζ s ht hp).2,
    fun j b term=>(hAmin C hA u Λ j b term ζ s ht hp).1⟩
end
end ColdStartV13.VisitTerminalRoughOriginalOrigins
#print axioms ColdStartV13.VisitTerminalRoughOriginalOrigins.selected
