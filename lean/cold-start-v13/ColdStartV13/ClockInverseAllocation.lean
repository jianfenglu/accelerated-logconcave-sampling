import ColdStartV13.ClockProductRows

/-! Isolate the unique all-right Leibniz allocation, so that the
other terms in the differentiated matrix inverse equation all
consume at least one derivative on the original matrix. -/
namespace ColdStartV13.ClockInverseAllocation
open ColdStartV13.ClockProductRows
noncomputable section
variable {ι : Type*}

def noLeft : (n : ℕ) → Allocation ι n
  | 0 => emptyAllocation
  | n+1 => rightAllocation (noLeft n)

def someLeft (n : ℕ) : List (Allocation ι n) :=
  (allocations n).filter (fun p=>decide (0<p.left))

theorem noLeft_zero (n : ℕ) : (noLeft (ι:=ι) n).left=0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem noLeft_left_word {n : ℕ} (d : Fin n→ι) :
    List.ofFn ((noLeft n).split d).1 = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (Fin.tail d)

theorem noLeft_right_word {n : ℕ} (d : Fin n→ι) :
    List.ofFn ((noLeft n).split d).2 = List.ofFn d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change List.ofFn (Fin.cons (d 0) ((noLeft n).split (Fin.tail d)).2) = List.ofFn d
    rw [List.ofFn_cons, ih]
    exact List.ofFn_succ.symm

theorem zero_filter (n : ℕ) :
    (allocations (ι:=ι) n).filter (fun p=>decide (p.left=0)) = [noLeft n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [noLeft,allocations,List.filter_append,List.filter_map,Function.comp_def,
      leftAllocation,rightAllocation,Nat.add_one_ne_zero,decide_false,List.filter_false,List.map_nil,
      List.nil_append]
    change List.map rightAllocation ((allocations (ι:=ι) n).filter (fun p=>decide (p.left=0))) =
      [rightAllocation (noLeft n)]
    rw [ih]
    rfl

theorem someLeft_mem {n : ℕ} {p : Allocation ι n} (hp : p∈someLeft n) : 0<p.left := by
  simpa only [someLeft,List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp hp).2

theorem allocations_split_sum {Y : Type*} [AddCommMonoid Y] (n : ℕ) (f : Allocation ι n→Y) :
    ((allocations n).map f).sum = f (noLeft n) + ((someLeft n).map f).sum := by
  have he :
      (((allocations n).filter (fun (p : Allocation ι n)=>decide (p.left=0)))++
         someLeft n).Perm (allocations n) := by
    unfold someLeft
    have hp := List.filter_append_perm (fun (p : Allocation ι n)=>decide (p.left=0)) (allocations n)
    simpa only [Function.comp_def, Nat.pos_iff_ne_zero,decide_not] using hp
  simpa only [zero_filter,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    List.sum_append] using (he.map f).symm.sum_eq

theorem allocations_left_weight (n : ℕ) (q : ℝ) :
    ((allocations (ι:=ι) n).map (fun p=>q^p.left)).sum=(1+q)^n := by
  induction n with
  | zero => simp [allocations,emptyAllocation]
  | succ n ih =>
    simp only [allocations,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      leftAllocation,rightAllocation,pow_succ',List.sum_map_mul_left,ih]
    ring

theorem someLeft_weight (n : ℕ) (q : ℝ) :
    (((someLeft (ι:=ι) n).map (fun p=>q^p.left)).sum)=(1+q)^n-1 := by
  have h := allocations_split_sum n (fun (p : Allocation ι n)=>q^p.left)
  rw [allocations_left_weight,noLeft_zero,pow_zero] at h
  linarith

end
end ColdStartV13.ClockInverseAllocation
#print axioms ColdStartV13.ClockInverseAllocation.allocations_split_sum
#print axioms ColdStartV13.ClockInverseAllocation.someLeft_weight
