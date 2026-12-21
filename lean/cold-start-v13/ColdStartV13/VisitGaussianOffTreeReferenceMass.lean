import ColdStartV13.VisitStorageBridge

open private ColdStartV13.VisitStorageBridge.row_sum_nonneg from ColdStartV13.VisitStorageBridge

namespace ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitController ColdStartV13.VisitStorageBridge
open Finset
noncomputable section

abbrev Ref {p d : ℕ} (cfg : Config p d) := Fin (activeRefs cfg.row).length

def rowAt {p d : ℕ} (cfg : Config p d) (j : Ref cfg) : Addr p × ℝ :=
  (activeRefs cfg.row).get j

def childSpeed {p d : ℕ} (cfg : Config p d) (j : Ref cfg) : ℝ :=
  ((cfg.scope.getRow (rowAt cfg j).1).map Stored.speed).getD 0

private theorem entry_zero {p d : ℕ} (scope : Scope p d) (a : Addr p × ℝ)
    (h : a.2=0) : entrySq scope a=0 := by
  unfold entrySq
  split <;> simp [h]

private theorem active_sum {p d : ℕ} (scope : Scope p d) (xs : List (Addr p×ℝ)) :
    ((xs.filter (fun a=>a.2≠0)).map (entrySq scope)).sum=(xs.map (entrySq scope)).sum := by
  let test : Addr p×ℝ→Bool := fun a=>decide (a.2≠0)
  change ((xs.filter test).map (entrySq scope)).sum=_
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h:a.2=0
    · have hF : ¬test a := by
        intro ht
        exact (of_decide_eq_true ht) h
      have e : (a::xs).filter test=xs.filter test :=
        List.filter_cons_of_neg (p:=test) (a:=a) (l:=xs) hF
      rw [e,ih,List.map_cons,List.sum_cons,entry_zero scope a h,zero_add]
    · have hF : test a := by
        change decide (a.2≠0)=true
        exact decide_eq_true h
      have e : (a::xs).filter test=a::xs.filter test :=
        List.filter_cons_of_pos (p:=test) (a:=a) (l:=xs) hF
      rw [e]
      change entrySq scope a + ((xs.filter test).map (entrySq scope)).sum =
        entrySq scope a + (xs.map (entrySq scope)).sum
      rw [ih]

/-- Squared normal correction in the exact active reference list.
Labels are native positions; disjoint visits do not merge when values
or numerical centers coincide. Stored speeds come from creator tables. -/
theorem actual {p d : ℕ} (cfg : Config p d) (hg : Good cfg) :
    shiftNorm cfg.scope cfg.row^2 =
      (∑ j : Ref cfg, ((rowAt cfg j).2/childSpeed cfg j)^2)/cfg.row.radius^2 := by
  rw [shiftNorm_sq_sum,div_pow]
  have hn : 0≤(cfg.row.refs.map (entrySq cfg.scope)).sum :=
    ColdStartV13.VisitStorageBridge.row_sum_nonneg cfg.scope cfg.row
  rw [Real.sq_sqrt hn]
  congr 1
  rw [←active_sum cfg.scope cfg.row.refs]
  change (((activeRefs cfg.row).map (entrySq cfg.scope)).sum)=_
  have he (j:Ref cfg) :
      entrySq cfg.scope (rowAt cfg j)=((rowAt cfg j).2/childSpeed cfg j)^2 := by
    have hmem : rowAt cfg j ∈ cfg.row.refs :=
      List.mem_of_mem_filter (List.get_mem _ _)
    have hs := hg.1.1 (rowAt cfg j) hmem
    unfold childSpeed entrySq
    cases h:cfg.scope.getRow (rowAt cfg j).1 with
    | none => simp [h] at hs
    | some row => rfl
  calc
    _ = (List.ofFn (fun j : Ref cfg=>entrySq cfg.scope (rowAt cfg j))).sum := by
      simp only [rowAt,List.get_eq_getElem,List.ofFn_getElem_eq_map]
    _ = ∑ j : Ref cfg,entrySq cfg.scope (rowAt cfg j) := by rw [List.sum_ofFn]
    _ = _ := Finset.sum_congr rfl (fun j _=>he j)
end
end ColdStartV13.VisitGaussianOffTreeReferenceMass
#print axioms ColdStartV13.VisitGaussianOffTreeReferenceMass.actual
