import ColdStartV13.VisitScheduledKernel

/-!
# Counted storage of actual visit tables

The pure mathematical controller uses functions for its row tables. This
module realizes them as finite ordered key/value blocks. A lookup consumes
an already stored value. In particular, a scope lookup never recomputes
arithmetic for any row of any block.
-/

namespace ColdStartV13.VisitPackedScope

open Finset VisitArithmetic VisitRuleArithmetic VisitTableArithmetic VisitGrid VisitController

noncomputable section

abbrev PackedTable (p d : ℕ) := List (Key p × Stored p d)
abbrev PackedScope (p d : ℕ) := List (PackedTable p d)

/-- The tag and each component of a key comparison are counted. -/
def keyEqRun {p : ℕ} (a b : Key p) : Exec Bool :=
  let tags : List VisitCost.ScalarOp := [.compare]
  match a,b with
  | .inl i, .inl j => ⟨decide (i.val = j.val), tags ++ [.compare]⟩
  | .inr (u,v,z), .inr (u',v',z') =>
    (compareEq u u').thenDo fun a =>
     (compareEq v v').thenDo fun b =>
      (compareEq z z').thenDo fun c => ⟨a && b && c, tags ++ [.compare,.compare]⟩
  | _, _ => ⟨false, tags⟩

theorem keyEqRun_exact {p : ℕ} (a b : Key p) : (keyEqRun a b).value = decide (a=b) := by
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [keyEqRun, Fin.ext_iff]
    | inr x => simp [keyEqRun]
  | inr x =>
    cases b with
    | inl i => simp [keyEqRun]
    | inr y =>
      rcases x with ⟨u,v,z⟩
      rcases y with ⟨u',v',z'⟩
      simp [keyEqRun, compareEq, Exec.thenDo, Fin.ext_iff, Bool.and_assoc]

theorem keyEqRun_count {p : ℕ} (a b : Key p) : (keyEqRun a b).tape.length ≤ 6 := by
  cases a with
  | inl i => cases b <;> simp [keyEqRun]
  | inr x =>
    cases b with
    | inl i => simp [keyEqRun]
    | inr y => rcases x with ⟨u,v,z⟩; rcases y with ⟨u',v',z'⟩; simp [keyEqRun, compareEq, Exec.thenDo]

def tableGetRun {p d : ℕ} (key : Key p) : PackedTable p d → Exec (Option (Stored p d))
  | [] => Exec.pure none
  | (k,x)::xs => (keyEqRun k key).thenDo fun hit =>
      if hit then Exec.pure (some x) else tableGetRun key xs

def PackedTable.read {p d : ℕ} (xs : PackedTable p d) (key : Key p) : Option (Stored p d) :=
  (tableGetRun key xs).value

theorem tableGetRun_count {p d : ℕ} (key : Key p) (xs : PackedTable p d) :
    (tableGetRun key xs).tape.length ≤ 6*xs.length := by
  induction xs with
  | nil => simp [tableGetRun, Exec.pure]
  | cons x xs ih =>
    rcases x with ⟨k,x⟩
    simp only [tableGetRun, Exec.thenDo, List.length_cons, Nat.mul_succ, List.length_append]
    have hk := keyEqRun_count k key
    split
    · simpa [Exec.pure] using (hk.trans (by omega : 6 ≤ 6*xs.length+6))
    · exact Nat.add_le_add ih hk |> fun h => by simpa [Nat.add_comm] using h

def nthRun {I : Type*} : List I → ℕ → Exec (Option I)
  | [], _ => Exec.pure none
  | x::xs, i => (compareEq i 0).thenDo fun hit =>
      if hit then Exec.pure (some x)
      else
        let j := i-1
        (⟨j, [.sub]⟩ : Exec ℕ).thenDo fun j' => nthRun xs j'

theorem nthRun_exact {I : Type*} (xs : List I) (i : ℕ) :
    (nthRun xs i).value = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i <;> simp [nthRun, compareEq, Exec.thenDo, Exec.pure, ih]

theorem nthRun_count {I : Type*} (xs : List I) (i : ℕ) :
    (nthRun xs i).tape.length ≤ 2*xs.length := by
  induction xs generalizing i with
  | nil => simp [nthRun, Exec.pure]
  | cons x xs ih =>
    cases i with
    | zero => simp [nthRun, compareEq, Exec.thenDo, Exec.pure]; omega
    | succ i =>
      simp [nthRun, compareEq, Exec.thenDo, Nat.mul_succ]
      have h := ih i
      omega

def scopeGetRun {p d : ℕ} (rows : PackedScope p d) (a : Addr p) : Exec (Option (Stored p d)) :=
  (nthRun rows a.1).thenDo fun o =>
    match o with
    | none => Exec.pure none
    | some table => tableGetRun a.2 table

def PackedScope.abstract {p d : ℕ} (rows : PackedScope p d) : Scope p d :=
  rows.map PackedTable.read

theorem scopeGetRun_exact {p d : ℕ} (rows : PackedScope p d) (a : Addr p) :
    (scopeGetRun rows a).value = rows.abstract.getRow a := by
  simp only [scopeGetRun, Exec.thenDo, nthRun_exact, PackedScope.abstract, Scope.getRow, List.getElem?_map]
  cases ho : rows[a.1]? <;> rfl

theorem scopeGetRun_count {p d : ℕ} (rows : PackedScope p d) (a : Addr p) (B : ℕ)
    (h : ∀ table ∈ rows, table.length ≤ B) :
    (scopeGetRun rows a).tape.length ≤ 2*rows.length+6*B := by
  simp only [scopeGetRun, Exec.thenDo, List.length_append, nthRun_exact]
  have hu := nthRun_count rows a.1
  cases ht : rows[a.1]? with
  | none => simpa [ht, Exec.pure] using hu.trans (Nat.le_add_right _ _)
  | some tab =>
    have hm := h tab (List.mem_of_getElem? ht)
    exact Nat.add_le_add hu ((tableGetRun_count a.2 tab).trans (Nat.mul_le_mul_left 6 hm))

theorem tableGetRun_mapKeys {I : Type*} {p d : ℕ} (f : I → Key p) (g : I → Stored p d)
    (xs : List I) (i : I) (h : Function.Injective f) (hi : i ∈ xs) :
    (tableGetRun (f i) (xs.map (fun j => (f j,g j)))).value = some (g i) := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases hx : x=i
    · subst x
      simp [tableGetRun, Exec.thenDo, Exec.pure, keyEqRun_exact]
    · have hh : f x ≠ f i := fun e => hx (h e)
      simp only [List.map_cons, tableGetRun, Exec.thenDo, keyEqRun_exact, decide_eq_true_eq, ite_eq_right hh]
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm hx))

theorem tableGetRun_absent {p d : ℕ} (xs : PackedTable p d) (key : Key p)
    (h : ∀ y ∈ xs, y.1 ≠ key) :
    (tableGetRun key xs).value = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp only [tableGetRun, Exec.thenDo, keyEqRun_exact, decide_eq_true_eq, ite_eq_right hx]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem allCube_mem {p : ℕ} (j : Cube p) : j ∈ allCube p := by
  rcases j with ⟨u,v,z⟩
  unfold allCube
  exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_flatMap.mpr
    ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨z, List.mem_finRange z, rfl⟩⟩⟩

def rootBlock {p d : ℕ} (X Z : Vec d) : PackedTable p d :=
  (List.finRange ((2^p)^2+1)).map (fun i => (Sum.inl i,initialStored X Z i))

def gridBlock {p d : ℕ} (rows : List (Stored p d)) : PackedTable p d :=
  ((allCube p).map Sum.inr).zip rows

theorem zip_map_same {I A B : Type*} (is : List I) (f : I → A) (g : I → B) :
    (is.map f).zip (is.map g) = is.map (fun i => (f i,g i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [ih]

theorem rootBlock_read {p d : ℕ} (X Z : Vec d) :
    (rootBlock (p:=p) X Z).read =
      Sum.elim (fun i => some (initialStored X Z i)) (fun _ => none) := by
  funext key
  cases key with
  | inl j =>
    exact tableGetRun_mapKeys Sum.inl (initialStored X Z) _ j Sum.inl_injective (List.mem_finRange j)
  | inr j =>
    apply tableGetRun_absent
    simp [rootBlock]

theorem gridBlock_read {p d : ℕ} (table : Cube p → Stored p d) :
    (gridBlock ((allCube p).map table)).read =
      Sum.elim (fun _ => none) (fun i => some (table i)) := by
  funext key
  rw [PackedTable.read, gridBlock, zip_map_same]
  cases key with
  | inl j =>
    apply tableGetRun_absent
    simp
  | inr j =>
    exact tableGetRun_mapKeys Sum.inr table _ j Sum.inr_injective (allCube_mem j)

theorem rootBlock_length_le {p d : ℕ} (X Z : Vec d) :
    (rootBlock (p:=p) X Z).length ≤ blockSize p := by
  simp only [rootBlock, List.length_map, List.length_finRange, blockSize]
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem gridBlock_length_le {p d : ℕ} (table : List (Stored p d)) :
    (gridBlock table).length ≤ blockSize p := by
  simp only [gridBlock, List.length_zip, List.length_map, allCube_length, blockSize]
  exact min_le_left _ _

structure PackedConfig (p d : ℕ) where
  row : Stored p d
  scope : PackedScope p d
  path : List (Edge p)
  task : Task

def PackedConfig.abstract {p d : ℕ} (cfg : PackedConfig p d) : Config p d :=
  ⟨cfg.row,cfg.scope.abstract,cfg.path,cfg.task⟩

def packedRoot {p d : ℕ} (task : Task) (X Z : Vec d) (i : Clock p) : PackedConfig p d :=
  ⟨initialStored X Z i,[rootBlock X Z],[.root i.val],task⟩

theorem packedRoot_abstract {p d : ℕ} (task : Task) (X Z : Vec d) (i : Clock p) :
    (packedRoot task X Z i).abstract = initialCfg task X Z i := by
  simp only [packedRoot, PackedConfig.abstract, PackedScope.abstract, List.map_cons, List.map_nil,
    rootBlock_read, initialCfg, initialScope]

def packedReferRun {p d : ℕ} (cfg : PackedConfig p d) (a : Addr p) : Exec (Option (PackedConfig p d)) :=
  (scopeGetRun cfg.scope a).thenDo fun found =>
    Exec.pure (found.map (fun row => {cfg with row := row, path := .reference a :: cfg.path, task := .auxiliary}))

theorem packedReferRun_abstract {p d : ℕ} (cfg : PackedConfig p d) (a : Addr p) :
    (packedReferRun cfg a).value.map PackedConfig.abstract = referCfg cfg.abstract a := by
  simp only [packedReferRun, Exec.thenDo, Exec.pure, scopeGetRun_exact, referCfg, PackedConfig.abstract,
    Option.map_map, Function.comp_def]

theorem packedReferRun_count {p d : ℕ} (cfg : PackedConfig p d) (a : Addr p) (B : ℕ)
    (h : ∀ table ∈ cfg.scope, table.length ≤ B) :
    (packedReferRun cfg a).tape.length ≤ 2*cfg.scope.length+6*B := by
  simp only [packedReferRun, Exec.thenDo, Exec.pure, List.append_nil]
  exact scopeGetRun_count cfg.scope a B h

def packedOutputRun {p d : ℕ} (cfg : PackedConfig p d) (new : PackedTable p d) (i : Clock p) :
    Exec (PackedConfig p d) :=
  (tableGetRun (.inr (outIndex i)) new).thenDo fun found =>
    let r := found.getD cfg.row
    Exec.pure {cfg with
      row := {r with speed := cfg.row.speed}
      scope := cfg.scope ++ [new]
      path := .output i.val :: cfg.path}

theorem packedOutputRun_abstract {p d : ℕ} (cfg : PackedConfig p d) (table : Cube p → Stored p d)
    (i : Clock p) :
    (packedOutputRun cfg (gridBlock ((allCube p).map table)) i).value.abstract =
      outputCfg cfg.abstract table i := by
  have hh := congrFun (gridBlock_read table) (Sum.inr (outIndex i))
  change (tableGetRun (Sum.inr (outIndex i)) _).value = some _ at hh
  simp only [packedOutputRun, Exec.thenDo, Exec.pure, hh, Option.getD_some, PackedConfig.abstract,
    PackedScope.abstract, List.map_append, List.map_cons, List.map_nil, gridBlock_read, outputCfg]

theorem packedOutputRun_count {p d : ℕ} (cfg : PackedConfig p d) (new : PackedTable p d) (i : Clock p) :
    (packedOutputRun cfg new i).tape.length ≤ 6*new.length := by
  simp only [packedOutputRun, Exec.thenDo, Exec.pure, List.append_nil]
  exact tableGetRun_count _ _

/-- Each real zero test is explicitly paid before choosing the active
references, even when it causes no call. -/
def activeRun {p : ℕ} : List (Addr p × ℝ) → Exec (List (Addr p × ℝ))
  | [] => Exec.pure []
  | aw::rest =>
    (⟨decide (aw.2 ≠ 0), [.compare]⟩ : Exec Bool).thenDo fun keep =>
      (activeRun rest).thenDo fun xs => Exec.pure (if keep then aw::xs else xs)

theorem activeRun_exact {p : ℕ} (xs : List (Addr p × ℝ)) :
    (activeRun xs).value = xs.filter (fun aw => aw.2 ≠ 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [activeRun, Exec.thenDo, Exec.pure, ih, h]

theorem activeRun_count {p : ℕ} (xs : List (Addr p × ℝ)) :
    (activeRun xs).tape.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [activeRun, Exec.thenDo, Exec.pure, ih, Nat.add_comm]

end
end ColdStartV13.VisitPackedScope
