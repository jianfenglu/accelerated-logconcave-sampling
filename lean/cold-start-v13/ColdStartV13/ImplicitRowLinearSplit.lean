import ColdStartV13.ImplicitRowStarCML

/-!
# Every two-slot split of a linear Fréchet coefficient

A degree-one coefficient has one input and one output. The only
nonempty splits are the actual matrix and its transpose. Their cap
is the Euclidean operator norm of the linear map.
-/

namespace ColdStartV13.ImplicitRowLinearSplit

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTensorSlots.toSplitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTensorSlots.splitFor_neg from ColdStartV13.ImplicitRowTensorSlots

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev S := PUnit.{1}⊕Fin 1
private def o : S := .inl PUnit.unit
private def i : S := .inr 0

private theorem eq_o_or_i (s : S) : s=o ∨ s=i := by
  cases s with
  | inl x => cases x; exact Or.inl rfl
  | inr k => exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))

/-- True matrix of a linear map in the physical orthonormal basis. -/
def linearMatrix (L : V ι→L[ℝ] V ι) (k j : ι) : ℝ := L (basisDir j) k

omit [DecidableEq ι] in
/-- Euclidean operator estimates use the square energy of the same
basis coordinates. -/
theorem sqrt_energy_eq_norm (z : V ι) : Real.sqrt (energy fun i=>z i) = ‖z‖ := by
  symm
  rw [PiLp.norm_eq_of_L2]
  congr 1
  exact sum_congr rfl (fun j _ => by simp)

theorem linearMatrix_splitBound (L : V ι→L[ℝ] V ι) : splitBound (linearMatrix L) ‖L‖ := by
  intro x y
  let X : V ι := WithLp.toLp 2 x
  let Y : V ι := WithLp.toLp 2 y
  have hy (k : ι) : action (linearMatrix L) y k = (L Y) k := by
    let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) k
    have hh := congrArg (π.comp L) (ColdStartV13.ImplicitRowStarCML.basisDir_sum Y)
    simpa only [π,Y,WithLp.ofLp_toLp,ContinuousLinearMap.comp_apply,map_sum,map_smul,
      PiLp.proj_apply,smul_eq_mul,action,linearMatrix,mul_comm] using hh
  have he : (∑ j,x j*action (linearMatrix L) y j) = inner ℝ X (L Y) := by
    simp only [hy,PiLp.inner_apply,Real.inner_apply,X]
  have hx : Real.sqrt (energy x)=‖X‖ := sqrt_energy_eq_norm X
  have hy' : Real.sqrt (energy y)=‖Y‖ := sqrt_energy_eq_norm Y
  rw [he,hx,hy']
  calc
    _ ≤ ‖X‖*‖L Y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖X‖*(‖L‖*‖Y‖) := mul_le_mul_of_nonneg_left (L.le_opNorm Y) (norm_nonneg _)
    _ = _ := by ring

omit [DecidableEq ι] in
private theorem oriented_twoSplit {T : Tensor S ι} {c : ℝ}
    (p : S→Prop) (ho : p o) (hi : ¬p i)
    (h : splitBound (fun x y=>T (Sum.elim (fun _=>x) (fun _=>y))) c) :
    ColdStartV13.ImplicitRowTensorSlots.splitFor T p c := by
  classical
  let ep : (Subtype p→ι)≃ι :=
    ⟨fun v=>v ⟨o,ho⟩,fun k _=>k,
      fun v=>funext (fun s=>by
        obtain h|h := eq_o_or_i s.val
        · exact congrArg v (Subtype.ext h.symm)
        · exact False.elim (hi (h ▸ s.property))),
      fun _=>rfl⟩
  let en : ({s // ¬p s}→ι)≃ι :=
    ⟨fun v=>v ⟨i,hi⟩,fun k _=>k,
      fun v=>funext (fun s=>by
        obtain h|h := eq_o_or_i s.val
        · exact False.elim ((h ▸ s.property) ho)
        · exact congrArg v (Subtype.ext h.symm)),
      fun _=>rfl⟩
  apply ColdStartV13.ImplicitRowTensorSlots.toSplitFor
  have hh := splitBound_reindex h ep en
  convert hh using 1
  funext x y
  unfold flatten
  apply congrArg T
  funext s
  obtain h|h := eq_o_or_i s
  · subst s
    exact dite_eq_left ho
  · subst s
    exact dite_eq_right hi

omit [DecidableEq ι] in
/-- All nonempty two-slot splits of a tensor controlled by its
ordered output/input matrix. -/
theorem twoSlot_allSplits {T : Tensor S ι} {c : ℝ}
    (h : splitBound (fun x y=>T (Sum.elim (fun _=>x) (fun _=>y))) c) : allSplits T c := by
  intro p hp hn
  by_cases ho : p o
  · have hi : ¬p i := by
      intro hi
      obtain ⟨s,hs⟩ := hn
      exact hs ((eq_o_or_i s).elim (fun h=>h ▸ ho) (fun h=>h ▸ hi))
    exact oriented_twoSplit p ho hi h
  · have hi : p i := by
      obtain ⟨s,hs⟩ := hp
      rcases eq_o_or_i s with h|h
      · exact False.elim (ho (h ▸ hs))
      · exact h ▸ hs
    exact ColdStartV13.ImplicitRowTensorSlots.splitFor_neg
      (oriented_twoSplit (fun s=>¬p s) ho (not_not_intro hi) h)

/-- The exact linear first coefficient's every split obeys the
ordinary Euclidean operator norm. -/
theorem first_coeff_allSplits (L : V ι→L[ℝ] V ι) :
    allSplits (coeffTensor ((continuousMultilinearCurryFin1 ℝ (V ι) (V ι)).symm L)) ‖L‖ := by
  apply twoSlot_allSplits
  change splitBound (linearMatrix L) ‖L‖
  exact linearMatrix_splitBound L

end
end ColdStartV13.ImplicitRowLinearSplit
