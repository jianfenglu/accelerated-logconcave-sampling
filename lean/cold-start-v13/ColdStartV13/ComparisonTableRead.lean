import ColdStartV13.ComparisonTableTree

/-! The comparison forces are read at exactly the physical output paths
with the source products of Fejér root and Clenshaw--Curtis edge weights. -/
namespace ColdStartV13.ComparisonTableRead

open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonMomentStep

noncomputable section

abbrev TypedWeighted (p : ℕ) := Node p × ℝ

def label {p : ℕ} (n : TypedWeighted p) : WeightedPath p :=
  (nodePath n.1.1 n.1.2,n.2)

def rootNodes (p : ℕ) : List (TypedWeighted p) :=
  (rootIndices p).map fun i : Clock p => ((i,[]),fejer (gridN p) i)

def nextNodes (p : ℕ) (prev : List (TypedWeighted p)) : List (TypedWeighted p) :=
  prev.flatMap fun n => (localWeights p).map fun j => ((n.1.1,j.1::n.1.2),n.2*j.2)

theorem rootNodes_label (p : ℕ) :
    (rootNodes p).map label = rootWeights p := by
  simp [rootNodes, rootWeights, List.map_map, label, nodePath, Function.comp_def]

theorem nextNodes_label (p : ℕ) (ns : List (TypedWeighted p)) :
    (nextNodes p ns).map label = nextLevel (localWeights p) (ns.map label) := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [nextNodes, List.flatMap_cons, List.map_append, List.map_cons, nextLevel,
      List.map_map, label, nodePath, Function.comp_def]
    exact congrArg (List.append _) ih

def frontier (p : ℕ) : ℕ → List (TypedWeighted p)
  | 0 => rootNodes p
  | n+1 => nextNodes p (frontier p n)

def sourceFrontier (p : ℕ) : ℕ → List (WeightedPath p)
  | 0 => rootWeights p
  | n+1 => nextLevel (localWeights p) (sourceFrontier p n)

theorem frontier_label (p n : ℕ) : (frontier p n).map label = sourceFrontier p n := by
  induction n with
  | zero => exact rootNodes_label p
  | succ n ih => rw [frontier,nextNodes_label,ih,sourceFrontier]

/-- The same root and child path order as the projection array. The
array stores levels 0,...,n-1, leaving level n as the terminal read. -/
theorem physicalWeights_frontiers (p n : ℕ) :
    physicalWeights p (n+1) =
      ((List.range n).map (sourceFrontier p)).flatten := by
  have h (k l : ℕ) : weightLevels (localWeights p) k (sourceFrontier p l) =
      ((List.range k).map fun j => sourceFrontier p (l+j)).flatten := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih =>
      rw [weightLevels,← sourceFrontier,ih,List.range_succ_eq_map]
      simp only [List.map_cons, List.flatten_cons, List.map_map, Function.comp_def, Nat.add_zero]
      congr 2
      apply List.map_congr_left
      intro j _
      congr 1
      omega
  simpa [physicalWeights, sourceFrontier] using h n 0

variable {p : ℕ} {q L : ℝ} {E D : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup D]

def readForce (F : Frame p q L E) (n : ℕ) (X Z : E) (W G : List (Edge p) → E) : E :=
  ((frontier p n).map fun a => a.2 • F.physicalForce X Z W G a.1.1 a.1.2).sum

def impulse (F : Frame p q L E) (n : ℕ) (b : ℝ)
    (X P Z : E) (W G : List (Edge p) → E) : E :=
  P-b • readForce F n X Z W G

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem list_sum_lipschitz {α : Type*} {g : α → D → E}
    (s : List α) (hg : ∀ x ∈ s, ∃ c : NNReal, LipschitzWith c (g x)) :
    ∃ C : NNReal, LipschitzWith C (fun d => (s.map (fun x => g x d)).sum) := by
  induction s with
  | nil =>
    exact ⟨0, by simpa only [List.map_nil,List.sum_nil] using
      (LipschitzWith.const (0:E) : LipschitzWith 0 (fun _ : D => (0:E)))⟩
  | cons x xs ih =>
    obtain ⟨_,hx⟩ := hg x List.mem_cons_self
    obtain ⟨_,hxs⟩ := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))
    exact ⟨_,hx.add hxs⟩

theorem impulse_lipschitz (F : Frame p q L E) (n : ℕ) (b : ℝ)
    {X P Z : D → E} {W G : List (Edge p) → D → E}
    {x u z : NNReal} (hX : LipschitzWith x X) (hP : LipschitzWith u P) (hZ : LipschitzWith z Z)
    (hW : ∀ j, ∃ c : NNReal, LipschitzWith c (W j))
    (hG : ∀ j, ∃ c : NNReal, LipschitzWith c (G j)) :
    ∃ C : NNReal, LipschitzWith C
      (fun d => impulse F n b (X d) (P d) (Z d) (fun j => W j d) (fun j => G j d)) := by
  have h (j : TypedWeighted p) : ∃ c : NNReal, LipschitzWith c
      (fun d => j.2 • F.physicalForce (X d) (Z d) (fun a => W a d) (fun a => G a d) j.1.1 j.1.2) := by
    obtain ⟨_,hf⟩ := F.physicalForce_lipschitz hX hZ hW hG j.1.1 j.1.2
    exact ⟨_,smul_lipschitz hf j.2⟩
  obtain ⟨_,hr⟩ := list_sum_lipschitz (frontier p n) (fun j _ => h j)
  exact ⟨_,hP.sub (smul_lipschitz hr b)⟩

end
end ColdStartV13.ComparisonTableRead
