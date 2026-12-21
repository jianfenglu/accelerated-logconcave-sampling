import ColdStartV13.ComparisonTableRead
import ColdStartV13.VisitArrayConditioning

/-! Exact fixed-length physical labels and linear Gaussian reads. The
independent local W-array uses the same finite internal labels as the
source physical tree, but is a separate fresh Gaussian draw. -/
namespace ColdStartV13.ComparisonPhysicalDraws
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonTableRead
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitOuterArithmetic

noncomputable section

theorem frontier_child_parent {p n : ℕ} {x : TypedWeighted p} (h : x ∈ ComparisonTableRead.frontier p (n+1)) :
    ∃ y ∈ ComparisonTableRead.frontier p n, ∃ j : Clock p, x.1 = (y.1.1,j::y.1.2) := by
  unfold ComparisonTableRead.frontier nextNodes at h
  rw [List.mem_flatMap] at h
  obtain ⟨y,hy,h⟩ := h
  rw [List.mem_map] at h
  obtain ⟨j,_,rfl⟩ := h
  exact ⟨y,hy,j.1,rfl⟩

theorem frontier_depth {p n : ℕ} {x : TypedWeighted p} (h : x ∈ ComparisonTableRead.frontier p n) :
    x.1.2.length = n := by
  induction n generalizing x with
  | zero =>
    unfold ComparisonTableRead.frontier rootNodes at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rfl
  | succ n ih =>
    obtain ⟨y,hy,j,hj⟩ := frontier_child_parent h
    rw [hj,List.length_cons,ih hy]

theorem frontier_ancestor {p n k : ℕ} {x : TypedWeighted p}
    (hx : x ∈ ComparisonTableRead.frontier p n) (hk : k ≤ n) :
    ∃ y ∈ ComparisonTableRead.frontier p k, y.1 = (x.1.1,x.1.2.drop (n-k)) := by
  induction n generalizing x with
  | zero =>
    have h0 : k = 0 := by omega
    subst k
    exact ⟨x,hx,rfl⟩
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      exact ⟨x,hx,by simp⟩
    obtain ⟨y,hy,j,he⟩ := frontier_child_parent hx
    obtain ⟨u,hu,hu'⟩ := ih hy (by omega)
    refine ⟨u,hu,?_⟩
    rw [he,show n+1-k = (n-k)+1 by omega, List.drop_succ_cons]
    exact hu'

theorem ancestor_exact_physical_label {p n k : ℕ} {x : TypedWeighted p}
    (hx : x ∈ ComparisonTableRead.frontier p n) (hk : k < n) :
    ∃ w, (nodePath x.1.1 (x.1.2.drop (n-k)), w) ∈ physicalWeights p (n+1) := by
  obtain ⟨y,hy,he⟩ := frontier_ancestor hx hk.le
  have hLabel : label y ∈ sourceFrontier p k := frontier_label p k ▸ List.mem_map_of_mem (f:=label) hy
  have hi : sourceFrontier p k ∈ (List.range n).map (sourceFrontier p) :=
    List.mem_map_of_mem (f:=sourceFrontier p) (List.mem_range.mpr hk)
  have hh := List.mem_flatten.mpr ⟨_,hi,hLabel⟩
  rw [← physicalWeights_frontiers] at hh
  exact ⟨y.2,by simpa only [label,he] using hh⟩

open Classical in
def pickSlot {p : ℕ} (H : ℕ) (path : List (Edge p)) : Fin (actualCount p H) :=
  ⟨(physicalWeights p H).findIdx (fun a => decide (path = a.1)) + 1,
    by
      unfold actualCount
      have h := List.findIdx_le_length (xs:=physicalWeights p H)
        (p:=fun a => decide (path=a.1))
      omega⟩

theorem pickSlot_exact {p H : ℕ} {path : List (Edge p)}
    (hx : ∃ w, (path,w) ∈ physicalWeights p H) :
    ∃ h : (pickSlot H path).val-1 < (physicalWeights p H).length,
      ((physicalWeights p H)[(pickSlot H path).val-1]'h).1 = path := by
  classical
  have h : ∃ a ∈ physicalWeights p H, decide (path=a.1) = true := by
    obtain ⟨w,hw⟩ := hx
    exact ⟨(path,w),hw,by simp⟩
  have hl := (physicalWeights p H).findIdx_lt_length_of_exists h
  have he := List.findIdx_getElem (w:=hl)
  refine ⟨by simpa only [pickSlot,Nat.add_sub_cancel] using hl,?_⟩
  exact (of_decide_eq_true he).symm

def readBlock {m d : ℕ} (j : Fin m) : ArraySpace m d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => toLp 2 (fun i : Fin d => z (j,i))
    map_add' := by intro x y; ext i; rfl
    map_smul' := by intro c x; ext i; rfl }

theorem readBlock_apply {m d : ℕ} (j : Fin m) (z : ArraySpace m d) (i : Fin d) :
    readBlock j z i = z (j,i) := rfl

abbrev Input (p H d : ℕ) := (Space d × Space d) ×
  (ArraySpace (actualCount p H) d × ArraySpace (actualCount p H) d)

def rootSlot (p H : ℕ) : Fin (actualCount p H) := ⟨0,by unfold actualCount; omega⟩

def comparisonZ {p H d : ℕ} (g₁ g₂ : ℝ) (z : Input p H d) : Space d :=
  readBlock (rootSlot p H) (replaceProjection (lift (actualDirection p H g₁ g₂)) z.1.2 z.2.1)

def comparisonG {p H d : ℕ} (g₁ g₂ : ℝ) (path : List (Edge p)) (z : Input p H d) : Space d :=
  readBlock (pickSlot H path) (replaceProjection (lift (actualDirection p H g₁ g₂)) z.1.2 z.2.1)

def comparisonW {p H d : ℕ} (path : List (Edge p)) (z : Input p H d) : Space d :=
  readBlock (pickSlot H path) z.2.2

set_option maxHeartbeats 1000000 in
private theorem conditioned_lipschitz {p H d : ℕ} (g₁ g₂ : ℝ) :
    ∃ C : NNReal, LipschitzWith C (fun z : Input p H d =>
      replaceProjection (lift (actualDirection p H g₁ g₂)) z.1.2 z.2.1) := by
  let R := ArraySpace (actualCount p H) d
  let E := Space d
  let J := lift (d:=d) (actualDirection p H g₁ g₂)
  have h₁ := (projection_lipschitz (E:=E×E) (R×R)).1
  have h₂ := (projection_lipschitz (E:=E×E) (R×R)).2
  have hP := (projection_lipschitz (E:=E) E).2.comp h₁
  have hZ := (projection_lipschitz (E:=R) R).1.comp h₂
  have h := (((remainder J).lipschitzWith.comp hZ).add (J.lipschitzWith.comp hP))
  simpa only [Function.comp_def, ← replaceProjection_split] using
    (show ∃ C : NNReal, LipschitzWith C _ from ⟨_,h⟩)

set_option maxHeartbeats 1000000 in
theorem comparisonZ_lipschitz {p H d : ℕ} (g₁ g₂ : ℝ) :
    ∃ C : NNReal, LipschitzWith C (comparisonZ (p:=p) (H:=H) (d:=d) g₁ g₂) := by
  obtain ⟨_,h⟩ := conditioned_lipschitz (p:=p) (H:=H) (d:=d) g₁ g₂
  exact ⟨_,(readBlock (rootSlot p H)).lipschitzWith.comp h⟩

theorem comparisonG_lipschitz {p H d : ℕ} (g₁ g₂ : ℝ) (α : List (Edge p)) :
    ∃ C : NNReal, LipschitzWith C (comparisonG (H:=H) (d:=d) g₁ g₂ α) := by
  obtain ⟨_,h⟩ := conditioned_lipschitz (p:=p) (H:=H) (d:=d) g₁ g₂
  exact ⟨_,(readBlock (pickSlot H α)).lipschitzWith.comp h⟩

theorem comparisonW_lipschitz {p H d : ℕ} (α : List (Edge p)) :
    ∃ C : NNReal, LipschitzWith C (comparisonW (H:=H) (d:=d) α) := by
  let R := ArraySpace (actualCount p H) d
  let E := Space d
  have h := ((projection_lipschitz (E:=R) R).2).comp
    (projection_lipschitz (E:=E×E) (R×R)).2
  exact ⟨_,(readBlock (pickSlot H α)).lipschitzWith.comp h⟩

variable {p d : ℕ} {q L : ℝ}

def frozenImpulse (F : ComparisonTableTree.Frame p q L (Space d)) (n : ℕ) (g₁ g₂ : ℝ)
    (z : Input p (n+1) d) : Space d :=
  impulse F n ((1/2)*sampleLength (1/16) g₁ g₂) z.1.1 z.1.2 (comparisonZ g₁ g₂ z)
    (fun j => comparisonW j z) (fun j => comparisonG g₁ g₂ j z)

set_option maxHeartbeats 1000000 in
theorem frozenImpulse_lipschitz (F : ComparisonTableTree.Frame p q L (Space d)) (n : ℕ) (g₁ g₂ : ℝ) :
    ∃ C : NNReal, LipschitzWith C (frozenImpulse F n g₁ g₂) := by
  let R := ArraySpace (actualCount p (n+1)) d
  let E := Space d
  have h₁ := (projection_lipschitz (E:=E×E) (R×R)).1
  have hX := (projection_lipschitz (E:=E) E).1.comp h₁
  have hP := (projection_lipschitz (E:=E) E).2.comp h₁
  obtain ⟨_,hZ⟩ := comparisonZ_lipschitz (p:=p) (H:=n+1) (d:=d) g₁ g₂
  exact impulse_lipschitz F n _ hX hP hZ
    (fun j => comparisonW_lipschitz j) (fun j => comparisonG_lipschitz g₁ g₂ j)

end
end ColdStartV13.ComparisonPhysicalDraws
