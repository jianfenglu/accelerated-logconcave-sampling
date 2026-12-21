import ColdStartV13.VisitNoisePathTrace

/-!
# The visited draw schedule is deterministic

Centers are the only fields of a stored state that depend on stochastic
realizations or on returned gradients. In particular, dropping zeros
from reference weights is not a random choice. Erasing centers proves
that the precise ordered request list is determined before any draws.
-/ 

namespace ColdStartV13.VisitDeterministicDraws

open VisitNoisePathTrace VisitGaussianSupply VisitController VisitGrid VisitScales
open MeasureTheory ProbabilityTheory

noncomputable section

def eraseRow {p d : ℕ} (r : Stored p d) : Stored p d := {r with center := 0}

def eraseBlock {p d : ℕ} (B : Key p → Option (Stored p d)) : Key p → Option (Stored p d) :=
  fun i => (B i).map eraseRow

def eraseCfg {p d : ℕ} (cfg : Config p d) : Config p d :=
  {cfg with row := eraseRow cfg.row, scope := cfg.scope.map eraseBlock}

theorem eraseCfg_idem {p d : ℕ} (cfg : Config p d) :
    eraseCfg (eraseCfg cfg) = eraseCfg cfg := by
  simp only [eraseCfg, eraseRow, List.map_map]
  congr 1
  apply List.map_congr_left
  intro B _
  funext i
  simp only [Function.comp_apply,eraseBlock,Option.map_map]
  cases B i <;> rfl

theorem getRow_erase {p d : ℕ} (scope : Scope p d) (a : Addr p) :
    Scope.getRow (scope.map eraseBlock) a = (scope.getRow a).map eraseRow := by
  unfold Scope.getRow
  rw [List.getElem?_map]
  cases scope[a.1]? <;> rfl

theorem refer_erase {p d : ℕ} (cfg : Config p d) (a : Addr p) :
    (referCfg cfg a).map eraseCfg = referCfg (eraseCfg cfg) a := by
  simp only [referCfg, eraseCfg, getRow_erase]
  cases cfg.scope.getRow a <;> rfl

theorem gridRow_erase {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G S' G' : Vec d) (i : Cube p) :
    eraseRow (gridRows q L cfg S G i) =
      eraseRow (gridRows q L (eraseCfg cfg) S' G' i) := by
  simp [eraseRow,gridRows,eraseCfg]

theorem output_erase {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G S' G' : Vec d) (i : Clock p) :
    eraseCfg (outputCfg cfg (gridRows q L cfg S G) i) =
      eraseCfg (outputCfg (eraseCfg cfg) (gridRows q L (eraseCfg cfg) S' G') i) := by
  simp only [eraseCfg,outputCfg,eraseRow,gridRows,List.map_append,List.map_cons,List.map_nil,List.length_map]
  have h : (cfg.scope.map eraseBlock).map eraseBlock = cfg.scope.map eraseBlock :=
    congrArg Config.scope (eraseCfg_idem cfg)
  rw [h]
  congr 3
  funext j
  cases j <;> rfl

abbrev Entry (p d : ℕ) := Edge p × Option (Config p d)

def eraseEntry {p d : ℕ} (c : Entry p d) : Entry p d :=
  (c.1,c.2.map eraseCfg)

theorem entries_erase {p d : ℕ} (q L : ℝ) (g g' : Vec d → Vec d) (w w' : Noise p d)
    (k : ℕ) (cfg : Config p d) :
    (childEntries q L g w k cfg).map eraseEntry =
      (childEntries q L g' w' k (eraseCfg cfg)).map eraseEntry := by
  simp only [childEntries,referenceEntries,List.map_append,List.map_map]
  congr 1
  · have ha : activeRefs (eraseCfg cfg).row = activeRefs cfg.row := rfl
    rw [ha]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply,eraseEntry]
    have hr : (referCfg (eraseCfg cfg) a.1).map eraseCfg = referCfg (eraseCfg cfg) a.1 := by
      rw [refer_erase,eraseCfg_idem]
    rw [refer_erase,hr]
  · have ha : (eraseCfg cfg).task = cfg.task := rfl
    rw [ha]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,eraseEntry,Option.map_some]
    congr 2
    unfold generatedTable
    apply output_erase

private theorem flatMap_eq_of_map_eq {α β γ : Type*} (erase : α → β) (f g : α → List γ)
    (hfg : ∀ x y, erase x = erase y → f x = g y) (xs ys : List α)
    (h : xs.map erase = ys.map erase) : xs.flatMap f = ys.flatMap g := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [List.flatMap_cons]
      rw [hfg _ _ h.1, ih ys h.2]

theorem internalConfigs_erased {p d : ℕ} (q L : ℝ) (g g' : Vec d → Vec d) (w w' : Noise p d)
    (k : ℕ) (cfg cfg' : Config p d) (h : eraseCfg cfg = eraseCfg cfg') :
    (internalConfigs q L g w k cfg).map eraseCfg =
      (internalConfigs q L g' w' k cfg').map eraseCfg := by
  induction k generalizing cfg cfg' with
  | zero => rfl
  | succ k ih =>
    simp only [internalConfigs,List.map_cons,h,List.map_flatMap]
    congr 1
    apply flatMap_eq_of_map_eq eraseEntry
    · intro x y he
      have heo := congrArg Prod.snd he
      rcases x with ⟨x,u⟩
      rcases y with ⟨y,v⟩
      change u.map eraseCfg = v.map eraseCfg at heo
      cases u <;> cases v <;> simp at heo ⊢
      exact ih _ _ heo
    · rw [entries_erase q L g (0:Vec d → Vec d) w (fun _ _ => 0),
        entries_erase q L g' (0:Vec d → Vec d) w' (fun _ _ => 0),h]

theorem erase_initial {p d : ℕ} (task : Task) (X Z X' Z' : Vec d) (i : Clock p) :
    eraseCfg (initialCfg task X Z i) = eraseCfg (initialCfg task X' Z' i) := by
  simp only [eraseCfg,initialCfg,initialScope,eraseRow,initialStored,List.map_cons,List.map_nil]
  congr 2
  funext a
  cases a <;> rfl

theorem physicalConfigs_erased {p d : ℕ} (q L : ℝ) (g g' : Vec d → Vec d) (w w' : Noise p d)
    (k : ℕ) (X Z X' Z' : Vec d) :
    (physicalInternalConfigs q L g w k X Z).map eraseCfg =
      (physicalInternalConfigs q L g' w' k X' Z').map eraseCfg := by
  simp only [physicalInternalConfigs,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact internalConfigs_erased q L g g' w w' k _ _ (erase_initial .physical X Z X' Z' i)

theorem requests_erase {p d : ℕ} (cs : List (Config p d)) :
    requests (cs.map eraseCfg) = requests cs := by
  rw [requests,List.flatMap_map]
  rfl

theorem physicalRequests_deterministic {p d : ℕ} (q L : ℝ) (g g' : Vec d → Vec d) (w w' : Noise p d)
    (k : ℕ) (X Z X' Z' : Vec d) :
    requests (physicalInternalConfigs q L g w k X Z) =
      requests (physicalInternalConfigs q L g' w' k X' Z') := by
  rw [← requests_erase, physicalConfigs_erased q L g g' w w' k X Z X' Z', requests_erase]

theorem decoderRequests_deterministic {p d : ℕ} (q L : ℝ) (g g' : Vec d → Vec d) (w w' : Noise p d)
    (k : ℕ) (X Z X' Z' : Vec d) :
    requests (internalConfigs q L g w k (initialCfg .decode X Z (firstRoot p))) =
      requests (internalConfigs q L g' w' k (initialCfg .decode X' Z' (firstRoot p))) := by
  rw [← requests_erase, internalConfigs_erased q L g g' w w' k _ _ (erase_initial .decode X Z X' Z' _),
    requests_erase]

end
end ColdStartV13.VisitDeterministicDraws
