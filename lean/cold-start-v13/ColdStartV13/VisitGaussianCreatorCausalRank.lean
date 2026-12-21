import ColdStartV13.VisitGaussianNativeCreatorStamp
import ColdStartV13.VisitErrorWeights

namespace ColdStartV13.VisitGaussianCreatorCausalRank
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianNativeCreatorStamp
open ColdStartV13.VisitScales ColdStartV13.VisitErrorWeights
noncomputable section

def StrictSuffix {p : ℕ} (a b : List (Edge p)) : Prop :=
  a <:+ b ∧ a.length<b.length

def Causal {p d : ℕ} (s : State p d) : Prop :=
  (∀ b,s.current=some b → StrictSuffix b.address s.cfg.path) ∧
  ∀ b,some b∈s.rows → StrictSuffix b.address s.cfg.path

private theorem suffix_step {p : ℕ} {a b : List (Edge p)} (e : Edge p)
    (h : a <:+ b) : StrictSuffix a (e::b) := by
  refine ⟨h.trans (List.suffix_cons e b),?_⟩
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le h.length_le

theorem root_causal {p d : ℕ} (t : Task) (X Z : Vec d) (i : Clock p) :
    Causal (root t X Z i) := by
  simp [Causal,VisitGaussianNativeCreatorStamp.root]

theorem output_causal {p d : ℕ} (q L : ℝ) {s : State p d} (h : Causal s)
    (S G : Vec d) (i : Clock p) : Causal (output q L s S G i) := by
  constructor
  · intro b hb
    change some (introduce s)=some b at hb
    have he := Option.some.inj hb
    subst b
    exact suffix_step (.output i.val) List.suffix_rfl
  · intro b hb
    change some b∈s.rows++[some (introduce s)] at hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact suffix_step (.output i.val) (h.2 b hb).1
    · have e : b=introduce s := Option.some.inj (List.mem_singleton.mp hb)
      subst b
      exact suffix_step (.output i.val) List.suffix_rfl

theorem reference_causal {p d : ℕ} {s s' : State p d} (h : Causal s)
    {a : Addr p} (ha : reference s a=some s') : Causal s' := by
  obtain ⟨hrows,hbirth⟩:=ref_inherits ha
  have hp : s'.cfg.path=.reference a::s.cfg.path := by
    unfold reference at ha
    cases he : s.cfg.scope.getRow a with
    | none => simp [he] at ha
    | some r =>
      have hs := (Option.some.inj (by simpa only [he,Option.map_some] using ha)).symm
      exact congrArg (Config.path ∘ State.cfg) hs
  constructor
  · intro b hb
    rw [hbirth] at hb
    have hie : s.rows[a.1]?=some (some b) := by
      cases he:s.rows[a.1]? with
      | none => simp [he] at hb
      | some x => simpa only [he,Option.getD_some] using congrArg some hb
    rw [hp]
    exact suffix_step (.reference a) (h.2 b (List.mem_of_getElem? hie)).1
  · intro b hb
    rw [hrows] at hb
    rw [hp]
    exact suffix_step (.reference a) (h.2 b hb).1

/-- This depth counts creators, not calls. The well-founded guard is
literal path length, supplied by the stamp's strict native suffix. -/
def depth {W : Type*} (vDepth : W→ℕ) (parent : W→Option W)
    (early : ∀ {v u},parent v=some u → vDepth u<vDepth v) (v : W) : ℕ :=
  match he : parent v with
  | none => 0
  | some u => depth vDepth parent early u + 1
termination_by vDepth v
decreasing_by exact early he

theorem depth_zero {W : Type*} (vDepth : W→ℕ) (parent : W→Option W)
    (early : ∀ {v u},parent v=some u → vDepth u<vDepth v) (v : W)
    (h : parent v=none) : depth vDepth parent early v=0 := by
  rw [depth,h]

theorem depth_parent {W : Type*} (vDepth : W→ℕ) (parent : W→Option W)
    (early : ∀ {v u},parent v=some u → vDepth u<vDepth v) {v u : W}
    (h : parent v=some u) :
    depth vDepth parent early v=depth vDepth parent early u+1 := by
  rw [depth,h]

theorem depth_le {W : Type*} (vDepth : W→ℕ) (parent : W→Option W)
    (early : ∀ {v u},parent v=some u → vDepth u<vDepth v) (v : W) :
    depth vDepth parent early v≤vDepth v := by
  have h (n : ℕ) : ∀ w,vDepth w=n → depth vDepth parent early w≤vDepth w := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      cases he : parent w with
      | none => rw [depth_zero _ _ _ _ he];exact Nat.zero_le _
      | some u =>
        rw [depth_parent _ _ _ he]
        have hu := early he
        exact (Nat.succ_le_succ (ih (vDepth u) (by omega) u rfl)).trans hu
  exact h (vDepth v) v rfl

/-- At every later use of a created row, its creator's native weight
is no greater. Creator depth and remaining visit rank are deliberately
different arguments. -/
theorem parent_weight {q t ρ : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (ht : 0<t) (hc : t≤cap q) (hScale : U q t≤ρ)
    {p : ℕ} {a b : List (Edge p)} (h : StrictSuffix a b)
    (H : ℕ) (hH : b.length≤H) :
    outputs q (H-a.length) t≤outputs q (H-b.length) ρ :=
  new_row_weight_lower hq hq' ht hc hScale _ _ (by have hlt:=h.2;omega)

end
end ColdStartV13.VisitGaussianCreatorCausalRank
#print axioms ColdStartV13.VisitGaussianCreatorCausalRank.reference_causal
#print axioms ColdStartV13.VisitGaussianCreatorCausalRank.depth_le
#print axioms ColdStartV13.VisitGaussianCreatorCausalRank.parent_weight
