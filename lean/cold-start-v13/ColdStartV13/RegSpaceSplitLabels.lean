import ColdStartV13.ImplicitRowTestedSlots

/-!
# Canonical split and output test labels for symmetric force tensors
-/

namespace ColdStartV13.RegSpaceSplitLabels

open Finset ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowTensorSlots.toSplitFor from ColdStartV13.ImplicitRowTensorSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-- Array of a fixed bipartition with arbitrarily chosen finite labels. -/
def labelledSplit {A B : Type*} (e : A⊕B≃S) (T : Tensor S ι) : (A→ι)→(B→ι)→ℝ :=
  fun u v=>T (Sum.elim u v ∘ e.symm)

omit [Fintype S] [Fintype ι] in
/-- Numerically symmetric tensors have identical matrix entries
after changing which slots receive the two prescribed lists. -/
theorem labelledSplit_perm {A B : Type*} (e f : A⊕B≃S) (T : Tensor S ι)
    (hT : ∀ (π : Equiv.Perm S) z,T (z∘π)=T z) :
    labelledSplit e T = labelledSplit f T := by
  funext u v
  have he : (Sum.elim u v ∘ f.symm) ∘ (e.symm.trans f) = Sum.elim u v ∘ e.symm := by
    funext s
    simp
  unfold labelledSplit
  rw [← he]
  exact hT _ _

/-- All ordinary split bounds of a symmetric finite tensor follow
from a representative at each positive pair of side dimensions. -/
theorem allSplits_of_labelledSizes (T : Tensor S ι) {c : ℝ}
    (hT : ∀ (π : Equiv.Perm S) z,T (z∘π)=T z)
    (hCan : ∀ m n : ℕ, (m+1)+(n+1)=Fintype.card S →
      ∃ e : Fin (m+1)⊕Fin (n+1)≃S, splitBound (labelledSplit e T) c) :
    allSplits T c := by
  classical
  intro p hp hq
  let m := Fintype.card (Subtype p)-1
  let n := Fintype.card {s // ¬p s}-1
  have hm0 : 0<Fintype.card (Subtype p) := Fintype.card_pos_iff.mpr ⟨⟨hp.choose,hp.choose_spec⟩⟩
  have hn0 : 0<Fintype.card {s // ¬p s} := Fintype.card_pos_iff.mpr ⟨⟨hq.choose,hq.choose_spec⟩⟩
  have hm : m+1=Fintype.card (Subtype p) := by dsimp [m]; omega
  have hn : n+1=Fintype.card {s // ¬p s} := by dsimp [n]; omega
  have hmn : (m+1)+(n+1)=Fintype.card S := by
    rw [hm,hn,← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl p)
  obtain ⟨e,he⟩ := hCan m n hmn
  let L : Fin (m+1) ≃ Subtype p := (finCongr hm).trans (Fintype.equivFin (Subtype p)).symm
  let R : Fin (n+1) ≃ {s // ¬p s} := (finCongr hn).trans (Fintype.equivFin {s // ¬p s}).symm
  let f := (Equiv.sumCongr L R).trans (Equiv.sumCompl p)
  rw [labelledSplit_perm e f T hT] at he
  have hh := splitBound_reindex he
    (Equiv.arrowCongr L.symm (Equiv.refl ι)) (Equiv.arrowCongr R.symm (Equiv.refl ι))
  have hE : (fun u v=>labelledSplit f T ((Equiv.arrowCongr L.symm (Equiv.refl ι)) u)
      ((Equiv.arrowCongr R.symm (Equiv.refl ι)) v)) = flatten T p := by
    funext u v
    unfold labelledSplit flatten
    apply congrArg T
    funext s
    by_cases h : p s
    · simp [f,Equiv.sumCompl_symm_apply_of_pos h,h]
    · simp [f,Equiv.sumCompl_symm_apply_of_neg h,h]
  rw [hE] at hh
  exact ColdStartV13.ImplicitRowTensorSlots.toSplitFor hh

/-- For a symmetric tensor, testing at any exterior label has the
same Hilbert--Schmidt norm as testing the distinguished output. -/
theorem tested_out_eq (T : Tensor S ι)
    (hT : ∀ (π : Equiv.Perm S) z,T (z∘π)=T z) (out s : S) (w : ι→ℝ) :
    hsNorm (testAt T s w)=hsNorm (testAt T out w) := by
  classical
  let e := Equiv.swap out s
  have he : rename e T=T := funext (hT e)
  have h := testAt_rename_hs e T out w
  rw [he,show e out=s from Equiv.swap_apply_left out s] at h
  exact h

end
end ColdStartV13.RegSpaceSplitLabels
