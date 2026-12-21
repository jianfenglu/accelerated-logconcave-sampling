import ColdStartV13.VisitArithmetic

/-!
# Recursive point-query controller of §5

This fixes the storage/ordering of coefficient columns and generates a
call tree. The field `value` is the reference return or physical weighted
force; the decoder does not evaluate the gradient at its chosen leaf.
Fresh Gaussian draws are inputs indexed by path and role. No probability
law or costs of generating the scalar coefficient blocks are proved here.
-/

namespace ColdStartV13.VisitController

open Real Finset
open Quadrature QuadratureFit VisitGrid VisitScales VisitShift Precision InitialRow
open VisitCoefficients

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Key (p : ℕ) := Clock p ⊕ Cube p
abbrev Addr (p : ℕ) := ℕ × Key p

structure Stored (p d : ℕ) where
  center : Vec d
  radius : ℝ
  speed : ℝ
  refs : List (Addr p × ℝ)

abbrev Scope (p d : ℕ) := List (Key p → Option (Stored p d))

def Scope.getRow {p d : ℕ} (scope : Scope p d) (a : Addr p) : Option (Stored p d) :=
  (scope[a.1]?).bind (fun table => table a.2)

inductive Edge (p : ℕ)
  | root (i : ℕ)
  | reference (a : Addr p)
  | output (i : ℕ)

inductive NoiseRole
  | shift | auxiliary | physical

abbrev Noise (p d : ℕ) := List (Edge p) → NoiseRole → Vec d

inductive Task
  | physical | auxiliary | decode
  deriving DecidableEq

structure Config (p d : ℕ) where
  row : Stored p d
  scope : Scope p d
  path : List (Edge p)
  task : Task

inductive Call
  | gradient | stop | accessError
  | descend (children : List Call)

def Call.gradientCount : Call → ℕ
  | .gradient => 1
  | .stop | .accessError => 0
  | .descend cs => sumChildren cs
where
  sumChildren : List Call → ℕ
    | [] => 0
    | t :: ts => t.gradientCount + sumChildren ts

structure Result (d : ℕ) where
  value : Vec d
  output : Option (Vec d)
  trace : Call

def bad (d : ℕ) : Result d := ⟨0, none, .accessError⟩

def allCube (p : ℕ) : List (Cube p) :=
  (List.finRange ((2^p)^2+1)).flatMap fun u =>
    (List.finRange (2^p+1)).flatMap fun v =>
      (List.finRange (2^p+1)).map fun z => (u,v,z)

theorem allCube_length (p : ℕ) :
    (allCube p).length = ((2^p)^2+1)*(2^p+1)*(2^p+1) := by
  simp [allCube, List.length_flatMap, List.map_const', List.length_finRange,
    List.sum_replicate, Nat.mul_assoc]

def shiftNorm {p d : ℕ} (scope : Scope p d) (row : Stored p d) : ℝ :=
  √((row.refs.map fun aw =>
      match scope.getRow aw.1 with
      | some referenced => (aw.2 / referenced.speed)^2
      | none => 0).sum) / row.radius

def outputWeight (p : ℕ) (i : Clock p) : ℝ :=
  clenshawCurtis (((2^p)^2)/2-1) i

def readGain {p d : ℕ} (noise : Noise p d) (cfg : Config p d) : Vec d :=
  noise cfg.path (if cfg.task = .physical then .physical
    else if cfg.task = .decode then .physical else .auxiliary)

def gridRows {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d) :
    Cube p → Stored p d := fun j =>
  let row := cfg.row
  let τ := row.radius*row.speed
  let ρ := R q τ
  let ω := endpoint ρ
  let fraction := tAt p ρ j/ω
  let angle := θAt p ρ L j
  let r' := row.radius * scale p ρ L j
  let a := coefficient p row.radius row.speed ρ L j
  { center := row.center + fraction • S + (row.radius * angle) • G
    radius := r'
    speed := V q τ/r'
    refs := (row.refs.map fun aw => (aw.1, (1-fraction)*aw.2)) ++
      ((allCube p).map fun v => ((cfg.scope.length, Sum.inr v), a v)) }

def outputCfg {p d : ℕ} (cfg : Config p d) (table : Cube p → Stored p d)
    (i : Clock p) : Config p d :=
  { cfg with
    row := { table (outIndex i) with speed := cfg.row.speed }
    scope := cfg.scope ++ [Sum.elim (fun _ => none) (fun index => some (table index))]
    path := .output i.val :: cfg.path }

def referCfg {p d : ℕ} (cfg : Config p d) (a : Addr p) :
    Option (Config p d) :=
  (cfg.scope.getRow a).map fun row =>
    { cfg with row := row, path := .reference a :: cfg.path, task := .auxiliary }

def activeRefs {p d : ℕ} (row : Stored p d) : List (Addr p × ℝ) :=
  row.refs.filter fun aw => aw.2 ≠ 0

def accumulate {d : ℕ} (rows : List (ℝ × Result d)) : Vec d :=
  rows.foldl (fun z v => z + v.1 • v.2.value) 0

/-- At terminal depth the decoder returns the center and issues no query.
At internal decoder nodes the reference subcalls are still full, but
only output 0 is visited, so the rest of the physical computation is absent. -/
def visit {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d) :
    ℕ → Config p d → Result d
  | 0, cfg => if cfg.task = .decode then ⟨0, some cfg.row.center, .stop⟩
       else ⟨gradient cfg.row.center, none, .gradient⟩
  | k+1, cfg =>
    let G := readGain noise cfg
    let ρ := R q (cfg.row.radius*cfg.row.speed)
    let σ := ForceTree.noiseVariance (outputWeight p) k
    let refs := (activeRefs cfg.row).map fun aw =>
      (aw.2, ((referCfg cfg aw.1).map fun x => visit q L gradient noise k x).getD (bad d))
    let S := accumulate refs +
      (cfg.row.radius * √((endpoint ρ)^2 - σ * (shiftNorm cfg.scope cfg.row)^2)) •
        noise cfg.path .shift
    let table := gridRows q L cfg S G
    let refTrace := refs.map fun x => x.2.trace
    if cfg.task = .decode then
      let answer := visit q L gradient noise k (outputCfg cfg table 0)
      { answer with trace := .descend (refTrace ++ [answer.trace]) }
    else
      let children := (List.finRange ((2^p)^2+1)).map fun i =>
        (outputWeight p i, visit q L gradient noise k (outputCfg cfg table i))
      let y := accumulate children
      ⟨if cfg.task = .auxiliary then y - cfg.row.speed⁻¹ • G else y,
       none, .descend (refTrace ++ children.map fun x => x.2.trace)⟩

theorem decoder_terminal {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (cfg : Config p d) (h : cfg.task = .decode) :
    (visit q L gradient noise 0 cfg).output = some cfg.row.center ∧
      (visit q L gradient noise 0 cfg).trace.gradientCount = 0 := by
  simp [visit, h, Call.gradientCount]

theorem decoder_output_eq {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d) (noise : Noise p d)
    (cfg : Config p d) (k : ℕ) (h : cfg.task = .decode) :
    ∃ y, (visit q L gradient noise k cfg).output = some y := by
  induction k generalizing cfg with
  | zero => exact ⟨_, (decoder_terminal q L gradient noise cfg h).1⟩
  | succ k ih =>
    rw [visit, ite_eq_left h]
    exact ih _ h

def gridN (p : ℕ) : ℕ := ((2^p)^2)/2-1

theorem order_gridN (p : ℕ) (hp : 1 ≤ p) : order (gridN p) = (2^p)^2 := by
  have hD : 2 ∣ (2^p)^2 := dvd_trans (pow_dvd_pow 2 hp) (dvd_pow_self _ (by decide))
  have h2 : 2 ≤ (2^p)^2 := (show 2 ≤ 2^p by simpa using Nat.pow_le_pow_right (by decide) hp).trans
    (Nat.le_self_pow (by decide) _)
  unfold order gridN
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ((2^p)^2)/2), Nat.mul_div_cancel' hD]

def rootCoeff (p : ℕ) (v : ℝ) (j : Clock p) : ℝ :=
  if h : j.val < order (gridN p)+1 then
    coeff (gridN p) (2^p) v ⟨j.val, h⟩
  else 0

theorem rootCoeff_exact {p : ℕ} (hp : 1 ≤ p) (v : ℝ) (j : Clock p) :
    rootCoeff p v j = coeff (gridN p) (2^p) v ⟨j.val, by
      rw [order_gridN p hp]
      exact j.isLt⟩ := by
  unfold rootCoeff
  split
  · rfl
  · rename_i h
    rw [order_gridN p hp] at h
    exact (h j.isLt).elim

def initialStored {p d : ℕ} (X Z : Vec d) (i : Clock p) : Stored p d :=
  let v := node ((2^p)^2) i
  { center := X + (v/2) • Z
    radius := √(1-(v/2)^2)
    speed := 1/2
    refs := ((List.finRange ((2^p)^2+1)).map fun j =>
        ((0, .inl j), rootCoeff p v j)) }

def initialScope {p d : ℕ} (X Z : Vec d) : Scope p d :=
  [Sum.elim (fun i => some (initialStored X Z i)) (fun _ => none)]

def initialCfg {p d : ℕ} (task : Task) (X Z : Vec d) (i : Clock p) : Config p d :=
  { row := initialStored X Z i
    scope := initialScope X Z
    path := [.root i.val]
    task := task }

def rootIndices (p : ℕ) : List (Clock p) :=
  (List.finRange ((2^p)^2+1)).filter fun i => i.val ≠ 0 ∧ i.val ≠ (2^p)^2

def firstRoot (p : ℕ) : Clock p := ⟨1, by
  have : 0 < ((2^p)^2:ℕ) := by positivity
  omega⟩

theorem firstRoot_interior {p : ℕ} (hp : 1 ≤ p) :
    (firstRoot p).val ≠ 0 ∧ (firstRoot p).val ≠ (2^p)^2 := by
  have h : 2 ≤ (2^p:ℕ) := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  change 1 ≠ 0 ∧ 1 ≠ (2^p)^2
  exact ⟨by decide, by nlinarith⟩

def physicalTraverse {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : Result d :=
  let children := (rootIndices p).map fun (i : Clock p) =>
    (fejer (gridN p) i, visit q L gradient noise k (initialCfg .physical X Z i))
  ⟨accumulate children, none, .descend (children.map fun x => x.2.trace)⟩

def decodeTraverse {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) : Result d :=
  visit q L gradient noise k (initialCfg .decode X Z (firstRoot p))

theorem decodeTraverse_output {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (noise : Noise p d) :
    ∃ y, (decodeTraverse q L k X Z gradient noise).output = some y :=
  decoder_output_eq q L gradient noise _ k rfl

def Scope.Covers {p d : ℕ} (scope : Scope p d) (row : Stored p d) : Prop :=
  ∀ aw ∈ row.refs, (scope.getRow aw.1).isSome

def blockSize (p : ℕ) : ℕ := ((2^p)^2+1)*(2^p+1)*(2^p+1)

def Good {p d : ℕ} (cfg : Config p d) : Prop :=
  (cfg.scope.Covers cfg.row ∧ cfg.row.refs.length ≤ cfg.scope.length * blockSize p) ∧
    ∀ a row, cfg.scope.getRow a = some row →
      cfg.scope.Covers row ∧ row.refs.length ≤ cfg.scope.length * blockSize p

theorem initialCfg_good {p d : ℕ} (X Z : Vec d) (task : Task) (i : Clock p) :
    Good (initialCfg task X Z i) := by
  have hc (j : Clock p) : (initialScope X Z).Covers (initialStored X Z j) ∧
      (initialStored X Z j).refs.length ≤ (initialScope (p:=p) X Z).length * blockSize p := by
    constructor
    · unfold Scope.Covers
      intro aw hw
      simp only [initialStored, List.mem_map] at hw
      obtain ⟨v, _, rfl⟩ := hw
      rfl
    · simp [initialStored, initialScope, blockSize]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨hc i, ?_⟩
  intro a row h
  rcases a with ⟨t,key⟩
  cases t with
  | zero =>
    cases key with
    | inl j => exact (by simpa [initialCfg, initialScope, Scope.getRow] using h.symm :
        row = initialStored X Z j) ▸ hc j
    | inr j => simp [initialCfg, initialScope, Scope.getRow] at h
  | succ t => simp [initialCfg, initialScope, Scope.getRow] at h

theorem Scope.getRow_of_outside {p d : ℕ} (scope : Scope p d) (a : Addr p)
    (h : scope.length ≤ a.1) : scope.getRow a = none := by
  unfold Scope.getRow
  rw [List.getElem?_eq_none_iff.mpr h]
  rfl

theorem Scope.getRow_append_of_inside {p d : ℕ} (scope : Scope p d)
    (last : Key p → Option (Stored p d)) (a : Addr p) (h : a.1 < scope.length) :
    (scope ++ [last] : Scope p d).getRow a = scope.getRow a := by
  unfold Scope.getRow
  rw [List.getElem?_append_left h]

theorem Scope.getRow_append_index {p d : ℕ} (scope : Scope p d)
    (last : Key p → Option (Stored p d)) (key : Key p) :
    (scope ++ [last] : Scope p d).getRow (scope.length,key) = last key := by
  unfold Scope.getRow
  rw [List.getElem?_append_right le_rfl]
  simp

theorem Scope.getRow_inside {p d : ℕ} {scope : Scope p d} {a : Addr p}
    (h : (scope.getRow a).isSome) : a.1 < scope.length := by
  by_contra! hh
  simp [scope.getRow_of_outside a hh] at h

theorem Scope.Covers.append {p d : ℕ} {scope : Scope p d} {row : Stored p d}
    (h : scope.Covers row) (last : Key p → Option (Stored p d)) : (scope ++ [last] : Scope p d).Covers row := by
  intro aw hw
  have haa := h aw hw
  rw [Scope.getRow_append_of_inside scope last aw.1 (Scope.getRow_inside haa)]
  exact haa

private def saveGrid {p d : ℕ} (table : Cube p → Stored p d) : Key p → Option (Stored p d) :=
  Sum.elim (fun _ => none) (fun index => some (table index))

theorem gridRows_good {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d) (h : Good cfg) (j : Cube p) :
    let table := gridRows q L cfg S G
    let scope := cfg.scope ++ [saveGrid table]
    scope.Covers (table j) ∧ (table j).refs.length ≤ scope.length * blockSize p := by
  dsimp only
  constructor
  · intro aw hw
    simp only [gridRows, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨old, hold, rfl⟩ | ⟨new, _, rfl⟩
    · exact (h.1.1.append (saveGrid (gridRows q L cfg S G))) old hold
    · rw [Scope.getRow_append_index]
      rfl
  · simp only [gridRows, List.length_append, List.length_map, List.length_singleton, allCube_length]
    change cfg.row.refs.length + blockSize p ≤ (cfg.scope.length+1)*blockSize p
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right h.1.2 _

theorem output_good {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d) (h : Good cfg) (i : Clock p) :
    Good (outputCfg cfg (gridRows q L cfg S G) i) := by
  let table := gridRows q L cfg S G
  let saved := saveGrid table
  refine ⟨gridRows_good q L cfg S G h (outIndex i), ?_⟩
  intro a row hr
  change (cfg.scope ++ [saved] : Scope p d).getRow a = some row at hr
  by_cases hi : a.1 < cfg.scope.length
  · rw [Scope.getRow_append_of_inside cfg.scope saved a hi] at hr
    refine ⟨(h.2 _ _ hr).1.append saved, ?_⟩
    exact (h.2 _ _ hr).2.trans (Nat.mul_le_mul_right _ (by simp [outputCfg]))
  · have hi' : a.1 < (cfg.scope ++ [saved]).length :=
      Scope.getRow_inside (by rw [hr]; rfl)
    have ha : a.1 = cfg.scope.length := by simp at hi'; omega
    rcases a with ⟨index,key⟩
    have ha' : index = cfg.scope.length := ha
    subst index
    rw [Scope.getRow_append_index] at hr
    cases key with
    | inl j => simp [saved, saveGrid] at hr
    | inr j =>
      have hrow : table j = row := Option.some.inj hr
      rw [← hrow]
      exact gridRows_good q L cfg S G h j

theorem referCfg_good {p d : ℕ} {cfg cfg' : Config p d} {a : Addr p}
    (h : Good cfg) (hr : referCfg cfg a = some cfg') :
    Good cfg' ∧ cfg'.scope = cfg.scope := by
  unfold referCfg at hr
  cases hs : cfg.scope.getRow a with
  | none => simp [hs] at hr
  | some row =>
    simp only [hs, Option.map_some] at hr
    have he : cfg' = { cfg with row := row, path := .reference a :: cfg.path, task := .auxiliary } :=
      (Option.some.inj hr).symm
    subst cfg'
    exact ⟨⟨h.2 _ _ hs, h.2⟩, rfl⟩

theorem Call.sumChildren_le (cs : List Call) (b : ℕ)
    (h : ∀ c ∈ cs, c.gradientCount ≤ b) :
    Call.gradientCount.sumChildren cs ≤ cs.length*b := by
  induction cs with
  | nil => simp [Call.gradientCount.sumChildren]
  | cons c cs ih =>
    rw [Call.gradientCount.sumChildren, List.length_cons]
    calc
      _ ≤ b + cs.length*b := Nat.add_le_add (h c (List.mem_cons_self ..))
        (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
      _ = _ := by ring

theorem activeRefs_bound {p d : ℕ} (cfg : Config p d) (h : Good cfg) :
    (activeRefs cfg.row).length ≤ cfg.scope.length * blockSize p :=
  (List.length_filter_le _ _).trans h.1.2

theorem visit_gradient_count {p d H : ℕ} (q L : ℝ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (k : ℕ) (cfg : Config p d) (hg : Good cfg) (hk : cfg.scope.length+k ≤ H) :
    (visit q L gradient noise k cfg).trace.gradientCount ≤
      VisitCost.fan (2^p) H ^ k := by
  let B := VisitCost.fan (2^p) H
  induction k generalizing cfg with
  | zero =>
    by_cases hd : cfg.task = .decode <;> simp [visit, hd, Call.gradientCount]
  | succ k ih =>
    let G := readGain noise cfg
    let ρ := R q (cfg.row.radius*cfg.row.speed)
    let σ := ForceTree.noiseVariance (outputWeight p) k
    let rs := (activeRefs cfg.row).map fun aw =>
      (aw.2, ((referCfg cfg aw.1).map fun x => visit q L gradient noise k x).getD (bad d))
    let S := accumulate rs +
      (cfg.row.radius * √((endpoint ρ)^2 - σ * (shiftNorm cfg.scope cfg.row)^2)) •
        noise cfg.path .shift
    let table := gridRows q L cfg S G
    let rTrace := rs.map fun x => x.2.trace
    have hr : ∀ c ∈ rTrace, c.gradientCount ≤ B^k := by
      intro c hc
      simp only [rTrace, rs, List.mem_map, exists_exists_and_eq_and] at hc
      obtain ⟨aw, _, ha⟩ := hc
      subst c
      cases hh : referCfg cfg aw.1 with
      | none => simp [bad, Call.gradientCount]
      | some cfg' =>
        obtain ⟨hgood,hscope⟩ := referCfg_good hg hh
        have hle : cfg'.scope.length+k ≤ H := by rw [hscope]; omega
        simpa [hh] using ih cfg' hgood hle
    have hrc : rTrace.length ≤ H*blockSize p := by
      simpa [rTrace, rs] using (activeRefs_bound cfg hg).trans
        (Nat.mul_le_mul_right _ (show cfg.scope.length ≤ H by omega))
    have hout (i : Clock p) :
        (visit q L gradient noise k (outputCfg cfg table i)).trace.gradientCount ≤ B^k := by
      apply ih _ (output_good q L cfg S G hg i)
      simp [outputCfg]
      omega
    have hrec (ts : List Call) (hc : ∀ c ∈ ts, c.gradientCount ≤ B^k)
        (hl : ts.length ≤ (2^p)^2+1) :
        (Call.descend (rTrace++ts)).gradientCount ≤ B^(k+1) := by
      rw [Call.gradientCount]
      have hnon : (rTrace ++ ts).length ≤ B := by
        rw [List.length_append]
        have he : B = 1+H*blockSize p+((2^p)^2+1) := by unfold B VisitCost.fan blockSize; ring
        rw [he]
        omega
      have hsum := Call.sumChildren_le (rTrace++ts) (B^k) (fun c hc' => by
        rcases List.mem_append.mp hc' with h | h
        · exact hr c h
        · exact hc c h)
      exact hsum.trans ((Nat.mul_le_mul_right _ hnon).trans_eq (by ring))
    by_cases hd : cfg.task = .decode
    · rw [visit, ite_eq_left hd]
      exact hrec [_] (fun c hc => by simpa only [List.mem_singleton.mp hc] using hout 0)
        (by simp)
    · rw [visit, ite_eq_right hd]
      let ts := (List.finRange ((2^p)^2+1)).map fun (i : Clock p) =>
        (visit q L gradient noise k (outputCfg cfg table i)).trace
      have hc : ∀ c ∈ ts, c.gradientCount ≤ B^k := by
        intro c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        exact hout i
      have hl : ts.length ≤ (2^p)^2+1 := by simp [ts]
      simp only [List.map_map, Function.comp_def]
      have ht := hrec ts hc hl
      dsimp only [rTrace, rs, ts] at ht
      simp only [List.map_map, Function.comp_def] at ht
      exact ht

theorem physical_gradient_count {p d k : ℕ} (q L : ℝ) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise p d) :
    (physicalTraverse q L k X Z gradient noise).trace.gradientCount ≤
      VisitCost.fan (2^p) (k+1) ^ (k+1) := by
  let cs := (rootIndices p).map fun (i : Clock p) =>
    (visit q L gradient noise k (initialCfg .physical X Z i)).trace
  let B := VisitCost.fan (2^p) (k+1)
  simp only [physicalTraverse, List.map_map]
  change (Call.descend cs).gradientCount ≤ B^(k+1)
  rw [Call.gradientCount]
  have hb : cs.length ≤ B := by
    have hh : (rootIndices p).length ≤ (2^p)^2+1 := by
      exact (List.length_filter_le _ _).trans_eq List.length_finRange
    simp only [cs, List.length_map]
    exact hh.trans (by unfold B VisitCost.fan; omega)
  exact (Call.sumChildren_le cs (B^k) (fun c hc => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact visit_gradient_count q L gradient noise k _ (initialCfg_good X Z .physical i) (by
      simp [initialCfg, initialScope, Nat.add_comm]))).trans
    ((Nat.mul_le_mul_right _ hb).trans_eq (by ring))

theorem decoder_gradient_count {p d k : ℕ} (q L : ℝ) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise p d) :
    (decodeTraverse q L k X Z gradient noise).trace.gradientCount ≤
      VisitCost.fan (2^p) (k+1) ^ k :=
  visit_gradient_count q L gradient noise k _ (initialCfg_good X Z .decode _) (by
    simp [initialCfg, initialScope, Nat.add_comm])

mutual

def Call.accessOK : Call → Bool
  | .gradient | .stop => true
  | .accessError => false
  | .descend cs => accessesOK cs

def Call.accessesOK : List Call → Bool
  | [] => true
  | c :: cs => c.accessOK && accessesOK cs

end

theorem Call.accessesOK_iff (cs : List Call) :
    Call.accessesOK cs = true ↔ ∀ c ∈ cs, c.accessOK = true := by
  induction cs with
  | nil => simp [Call.accessesOK]
  | cons c cs ih => simp [Call.accessesOK, ih]

theorem visit_accessOK {p d : ℕ} (q L : ℝ) (gradient : Vec d → Vec d)
    (noise : Noise p d) (k : ℕ) (cfg : Config p d) (hg : Good cfg) :
    (visit q L gradient noise k cfg).trace.accessOK = true := by
  induction k generalizing cfg with
  | zero =>
    by_cases hd : cfg.task = .decode <;> simp [visit, hd, Call.accessOK]
  | succ k ih =>
    let G := readGain noise cfg
    let ρ := R q (cfg.row.radius*cfg.row.speed)
    let σ := ForceTree.noiseVariance (outputWeight p) k
    let rs := (activeRefs cfg.row).map fun aw =>
      (aw.2, ((referCfg cfg aw.1).map fun x => visit q L gradient noise k x).getD (bad d))
    let S := accumulate rs +
      (cfg.row.radius * √((endpoint ρ)^2 - σ * (shiftNorm cfg.scope cfg.row)^2)) •
        noise cfg.path .shift
    let table := gridRows q L cfg S G
    let rTrace := rs.map fun x => x.2.trace
    have hr : ∀ c ∈ rTrace, c.accessOK = true := by
      intro c hc
      simp only [rTrace, rs, List.mem_map, exists_exists_and_eq_and] at hc
      obtain ⟨aw, hw, ha⟩ := hc
      subst c
      have hw' : aw ∈ cfg.row.refs := (List.mem_filter.mp hw).1
      have hsome := hg.1.1 aw hw'
      cases hh : referCfg cfg aw.1 with
      | none =>
        unfold referCfg at hh
        cases ho : cfg.scope.getRow aw.1 with
        | none => simp [ho] at hsome
        | some a => simp [ho] at hh
      | some cfg' =>
        simpa [hh] using ih cfg' (referCfg_good hg hh).1
    have hout (i : Clock p) :
        (visit q L gradient noise k (outputCfg cfg table i)).trace.accessOK = true :=
      ih _ (output_good q L cfg S G hg i)
    have hrec (ts : List Call) (hc : ∀ c ∈ ts, c.accessOK = true) :
        (Call.descend (rTrace++ts)).accessOK = true := by
      rw [Call.accessOK, Call.accessesOK_iff]
      intro c h
      rcases List.mem_append.mp h with h | h
      · exact hr c h
      · exact hc c h
    by_cases hd : cfg.task = .decode
    · rw [visit, ite_eq_left hd]
      exact hrec [_] (fun c hc => by simpa only [List.mem_singleton.mp hc] using hout 0)
    · rw [visit, ite_eq_right hd]
      let ts := (List.finRange ((2^p)^2+1)).map fun (i : Clock p) =>
        (visit q L gradient noise k (outputCfg cfg table i)).trace
      have hc : ∀ c ∈ ts, c.accessOK = true := by
        intro c hc
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
        exact hout i
      have ht := hrec ts hc
      dsimp only [rTrace, rs, ts] at ht
      simp only [List.map_map, Function.comp_def] at ht
      simp only [List.map_map, Function.comp_def]
      exact ht

theorem physical_accessOK {p d k : ℕ} (q L : ℝ) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise p d) :
    (physicalTraverse q L k X Z gradient noise).trace.accessOK = true := by
  simp only [physicalTraverse, List.map_map, Call.accessOK, Call.accessesOK_iff]
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact visit_accessOK q L gradient noise k _ (initialCfg_good X Z .physical i)

theorem decoder_accessOK {p d k : ℕ} (q L : ℝ) (X Z : Vec d) (gradient : Vec d → Vec d)
    (noise : Noise p d) :
    (decodeTraverse q L k X Z gradient noise).trace.accessOK = true :=
  visit_accessOK q L gradient noise k _ (initialCfg_good X Z .decode _)

end
end ColdStartV13.VisitController
