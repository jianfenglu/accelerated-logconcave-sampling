import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Compactness.Compact

/-! A finite norming family on any compact range of a matrix field.
No eigenvalue regularity is needed to smooth the operator norm. -/
namespace ColdStartV13.VisitFiniteNorming
open Set
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem finite_norming_family {K : Set F} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset (F →L[ℝ] ℝ), s.Nonempty ∧ (∀ l ∈ s, ‖l‖ ≤ 1) ∧
      ∀ x ∈ K, ∃ l ∈ s, ‖x‖ < l x+η := by
  classical
  let Dual := {l : F →L[ℝ] ℝ // ‖l‖ ≤ 1}
  let U : Dual → Set F := fun l => {x | ‖x‖ < l.1 x+η}
  have hO (l : Dual) : IsOpen (U l) := isOpen_lt continuous_norm (l.1.continuous.add continuous_const)
  have hCover : K ⊆ ⋃ l, U l := by
    intro x _
    obtain ⟨l,hL,hx⟩ := exists_dual_vector'' ℝ x
    apply mem_iUnion.mpr
    refine ⟨⟨l,hL⟩,?_⟩
    change ‖x‖ < l x+η
    change l x = ‖x‖ at hx
    rw [hx]
    linarith
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U hO hCover
  let s : Finset (F →L[ℝ] ℝ) := insert 0 (t.map ⟨Subtype.val,Subtype.val_injective⟩)
  refine ⟨s,⟨0,Finset.mem_insert_self _ _⟩,?_,?_⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with h | h
    · rw [h,norm_zero]
      norm_num
    · obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp h
      exact k.2
  · intro x hx
    obtain ⟨l,hxl⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hL,hxl⟩ := mem_iUnion.mp hxl
    exact ⟨l.1,Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨l,hL,rfl⟩),hxl⟩

end
end ColdStartV13.VisitFiniteNorming
open ColdStartV13.VisitFiniteNorming
#print axioms finite_norming_family
