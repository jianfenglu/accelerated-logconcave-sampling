import ColdStartV13.VisitStorageBridge
import Mathlib.Data.List.Nodup

/-!
# No repeated reference address within a live node

The state installs rows from each cube under one new table index.
Inherited addresses are strictly older, and cube keys themselves are
unique. The invariant is propagated when following either branch kind.
-/ 

namespace ColdStartV13.VisitDistinctReferences

open VisitController VisitGrid VisitStorageBridge Precision

noncomputable section

theorem allCube_nodup (p : ℕ) : (allCube p).Nodup := by
  unfold allCube
  apply List.nodup_flatMap.mpr
  constructor
  · intro u _
    apply List.nodup_flatMap.mpr
    constructor
    · intro v _
      apply (List.nodup_finRange _).map
      intro a b h
      exact congrArg (fun x : Cube p => x.2.2) h
    · apply (List.nodup_finRange _).imp
      intro v v' hneq x h₁ h₂
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp h₁
      obtain ⟨z',_,he⟩ := List.mem_map.mp h₂
      exact hneq (congrArg (fun x : Cube p => x.2.1) he).symm
  · apply (List.nodup_finRange _).imp
    intro u u' hneq x h₁ h₂
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h₁
    obtain ⟨v',_,hv'⟩ := List.mem_flatMap.mp h₂
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨z',_,he⟩ := List.mem_map.mp hv'
    exact hneq (congrArg (fun x : Cube p => x.1) he).symm

def Stored.distinctAddress {p d : ℕ} (row : Stored p d) : Prop :=
  (row.refs.map Prod.fst).Nodup

def DistinctConfig {p d : ℕ} (cfg : Config p d) : Prop :=
  Stored.distinctAddress cfg.row ∧
  ∀ a row, cfg.scope.getRow a = some row → Stored.distinctAddress row

private theorem initialDistinctRow {p d : ℕ} (X Z : Vec d) (i : Clock p) :
    Stored.distinctAddress (initialStored X Z i) := by
  unfold Stored.distinctAddress initialStored
  rw [List.map_map]
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro a b h
  exact Sum.inl.inj (congrArg Prod.snd h)

theorem initialDistinct {p d : ℕ} (X Z : Vec d) (task : Task) (i : Clock p) :
    DistinctConfig (initialCfg task X Z i) := by
  refine ⟨initialDistinctRow X Z i, ?_⟩
  intro a row h
  rcases a with ⟨j,key⟩
  cases j with
  | zero =>
    cases key with
    | inl j => exact (by simpa [initialCfg, initialScope, Scope.getRow] using h.symm :
        row = initialStored X Z j) ▸ initialDistinctRow X Z j
    | inr j => simp [initialCfg, initialScope, Scope.getRow] at h
  | succ j => simp [initialCfg, initialScope, Scope.getRow] at h

theorem gridRows_distinct {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hc : cfg.scope.Covers cfg.row) (hd : Stored.distinctAddress cfg.row) (i : Cube p) :
    Stored.distinctAddress (gridRows q L cfg S G i) := by
  simp only [Stored.distinctAddress, gridRows, List.map_append, List.map_map]
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact hd
  · apply List.Nodup.map _ (allCube_nodup p)
    intro a b h
    exact Sum.inr.inj (congrArg Prod.snd h)
  · intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
    have hh := Scope.getRow_inside (hc a' ha')
    have he : a'.1.1 = cfg.scope.length := congrArg Prod.fst hab
    omega

theorem outputDistinct {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (hc : cfg.scope.Covers cfg.row) (hd : DistinctConfig cfg) (i : Clock p) :
    DistinctConfig (outputCfg cfg (gridRows q L cfg S G) i) := by
  let table := gridRows q L cfg S G
  let saved : Key p → Option (Stored p d) := Sum.elim (fun _ => none) (fun j => some (table j))
  refine ⟨gridRows_distinct q L cfg S G hc hd.1 (outIndex i),?_⟩
  intro addr row hr
  change (cfg.scope ++ [saved] : Scope p d).getRow addr = some row at hr
  by_cases hi : addr.1 < cfg.scope.length
  · rw [Scope.getRow_append_of_inside cfg.scope saved addr hi] at hr
    exact hd.2 _ _ hr
  · have hi' : addr.1 < (cfg.scope ++ [saved]).length :=
      Scope.getRow_inside (by rw [hr]; rfl)
    have ha : addr.1 = cfg.scope.length := by simp at hi'; omega
    rcases addr with ⟨index,key⟩
    change index = cfg.scope.length at ha
    subst index
    rw [Scope.getRow_append_index] at hr
    cases key with
    | inl j => simp [saved] at hr
    | inr j =>
      have hrow : table j = row := Option.some.inj hr
      rw [← hrow]
      exact gridRows_distinct q L cfg S G hc hd.1 j

theorem referDistinct {p d : ℕ} {cfg cfg' : Config p d} {a : Addr p}
    (hd : DistinctConfig cfg) (hr : referCfg cfg a = some cfg') : DistinctConfig cfg' := by
  unfold referCfg at hr
  cases ht : cfg.scope.getRow a with
  | none => simp [ht] at hr
  | some row =>
    simp only [ht,Option.map_some,Option.some.injEq] at hr
    subst cfg'
    exact ⟨hd.2 a row ht,hd.2⟩

theorem liveDistinct {A K s d j : ℕ} {cfg : Config (s*A) d}
    (h : Live A K s d j cfg) : Good cfg ∧ DistinctConfig cfg := by
  induction h with
  | root task X Z i => exact ⟨initialCfg_good X Z task i,initialDistinct X Z task i⟩
  | reference _ _ h _ ih => exact ⟨(referCfg_good ih.1 h).1,referDistinct ih.2 h⟩
  | output _ S G i _ ih =>
    exact ⟨output_good _ _ _ S G ih.1 i,outputDistinct _ _ _ S G ih.1.1.1 ih.2 i⟩

theorem activeRefs_distinct {p d : ℕ} (row : Stored p d) (h : Stored.distinctAddress row) :
    ((activeRefs row).map Prod.fst).Nodup := by
  exact h.sublist ((List.filter_sublist (l:=row.refs)).map Prod.fst)

end
end ColdStartV13.VisitDistinctReferences
