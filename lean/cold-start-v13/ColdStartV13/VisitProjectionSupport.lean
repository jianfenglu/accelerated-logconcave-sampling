import ColdStartV13.VisitGradientNormalization

/-!
# No missing conditioned slot on a physical internal path

The raw cache API uses an explicit default on malformed inputs. For the
generated projection and the intended physical tree, each requested
internal path is present. The parallel unconditioned decoder statement
uses its single clipped path.
-/

namespace ColdStartV13.VisitProjectionSupport

open VisitProjectionWeights VisitProjectionCache VisitOuterArithmetic
open VisitArithmetic VisitController VisitGrid VisitDecoderArithmeticCore

noncomputable section

inductive PhysicalPath (p : ℕ) : ℕ → List (Edge p) → Prop
  | root (i : Clock p) (hi : i ∈ rootIndices p) : PhysicalPath p 0 [.root i.val]
  | output {j : ℕ} {path : List (Edge p)} (parent : PhysicalPath p j path) (i : Clock p) :
    PhysicalPath p (j+1) (.output i.val::path)

def levelAt {p : ℕ} (ls : List (Clock p × ℝ)) (xs : List (WeightedPath p)) :
    ℕ → List (WeightedPath p)
  | 0 => xs
  | k+1 => nextLevel ls (levelAt ls xs k)

theorem levelAt_succ {p : ℕ} (ls : List (Clock p × ℝ)) (xs : List (WeightedPath p)) (k : ℕ) :
    levelAt ls xs (k+1) = levelAt ls (nextLevel ls xs) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nextLevel ls (levelAt ls xs (k+1)) = nextLevel ls (levelAt ls (nextLevel ls xs) k)
    rw [ih]

theorem levelAt_mem_weightLevels {p : ℕ} (ls : List (Clock p × ℝ)) (xs : List (WeightedPath p)) (k j : ℕ)
    (hjk : j < k) (x : WeightedPath p) (h : x ∈ levelAt ls xs j) : x ∈ weightLevels ls k xs := by
  induction k generalizing xs j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact List.mem_append_left _ h
    | succ j =>
      rw [levelAt_succ] at h
      exact List.mem_append_right _ (ih _ _ (by omega) h)

theorem PhysicalPath.has_weight {p j : ℕ} {path : List (Edge p)} (h : PhysicalPath p j path)
    (H : ℕ) (hH : j < H-1) :
    ∃ w, (path,w) ∈ physicalWeights p H := by
  have hh : ∃ w, (path,w) ∈ levelAt (localWeights p) (rootWeights p) j := by
    induction h with
    | root i hi =>
      exact ⟨Quadrature.fejer (gridN p) i, List.mem_map_of_mem (f:=fun j : Clock p =>
        ([Edge.root (p:=p) j.val],Quadrature.fejer (gridN p) j)) hi⟩
    | output parent i ih =>
      obtain ⟨w,hw⟩ := ih (by omega)
      refine ⟨w*outputWeight p i, List.mem_flatMap.mpr ⟨_,hw,?_⟩⟩
      apply (List.mem_map.mpr ⟨(i,outputWeight p i),?_,rfl⟩)
      exact List.mem_map_of_mem (f:=fun i : Clock p => (i,outputWeight p i)) (List.mem_finRange _)
  obtain ⟨w,hw⟩ := hh
  exact ⟨w,levelAt_mem_weightLevels _ _ _ _ hH _ hw⟩

theorem prepareCacheRun_keys {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) (hbase : base.length = (physicalWeights p H).length+2) :
    ((prepareCacheRun (p:=p) H P s base).value.2.map Prod.fst) = (physicalWeights p H).map Prod.fst := by
  rw [prepareCacheRun_exact hp]
  unfold cacheFromProjected
  apply List.map_fst_zip
  simp only [List.length_map, List.length_tail, conditionalArray, projectionDirection,
    List.length_zip, List.length_cons, List.length_append, List.length_nil, hbase]
  omega

theorem cacheRead_present {p d : ℕ} (path : List (Edge p)) (entries : Cache p d)
    (h : path ∈ entries.map Prod.fst) :
    ∃ y, cacheRead path entries = some y := by
  classical
  induction entries with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨key,Y⟩
    by_cases hkey : path=key
    · exact ⟨Y,by simp [cacheRead,hkey]⟩
    · have hh : path ∈ List.map Prod.fst xs := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hkey
      obtain ⟨y,hy⟩ := ih hh
      exact ⟨y,by simpa [cacheRead,hkey] using hy⟩

theorem prepareCacheRun_covers {p d : ℕ} (hp : 1 ≤ p) (H : ℕ) (P : Vec d) (s : ℝ)
    (base : List (Vec d)) (hbase : base.length = (physicalWeights p H).length+2)
    {j : ℕ} {path : List (Edge p)} (hpath : PhysicalPath p j path) (hj : j < H-1) :
    ∃ y, (cacheReadRun path (prepareCacheRun (p:=p) H P s base).value.2).value = some y := by
  rw [cacheReadRun_exact]
  apply cacheRead_present
  rw [prepareCacheRun_keys hp H P s base hbase]
  obtain ⟨w,hw⟩ := hpath.has_weight H hj
  exact List.mem_map_of_mem (f:=Prod.fst) hw

theorem decoderCacheRun_keys {p d : ℕ} (k : ℕ) (base : List (Vec d)) (hbase : base.length = k) :
    ((decoderCacheRun p k base).value.map Prod.fst) = initialDecoderPaths p k := by
  rw [decoderCacheRun_exact]
  apply List.map_fst_zip
  simp [initialDecoderPaths, decoderPaths_length, hbase]

theorem decoderCacheRun_covers {p d : ℕ} (k : ℕ) (base : List (Vec d)) (hbase : base.length = k)
    (path : List (Edge p)) (hpath : path ∈ initialDecoderPaths p k) :
    ∃ y, (cacheReadRun path (decoderCacheRun p k base).value).value = some y := by
  rw [cacheReadRun_exact]
  apply cacheRead_present
  rw [decoderCacheRun_keys k base hbase]
  exact hpath

end
end ColdStartV13.VisitProjectionSupport
