import ColdStartV13.VisitTriangularTrace
import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitSparePhysical
namespace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTriangularTrace ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 750000
inductive Slots (m : ℕ) : ℕ→Type
  | root (k : Fin m) : Slots m 0
  | next {n : ℕ} (r : Slots m n) (w g : Fin m) : Slots m (n+1)

def Slots.rows {m n : ℕ} : Slots m n → List (Fin m)
  | .root j => [j]
  | .next r w g => w::g::r.rows

def atom {m d : ℕ} (k : Fin m) : Space d →L[ℝ] Space d×ArraySpace m d :=
  (0 : Space d→L[ℝ]Space d).prod (lift (basis k))

def peek {m d : ℕ} (k : Fin m) : Space d×ArraySpace m d →L[ℝ] Space d :=
  (readBlock k).comp (ContinuousLinearMap.snd ℝ _ _)

theorem peek_atom {m d : ℕ} (i k : Fin m) (y : Space d) :
    peek i (atom k y) = (if i=k then y else 0) := by
  ext j
  change basis k i * y j = _
  by_cases h : i=k
  · simp [basis,h]
  · simp [basis,h]

def Slots.pack {m n d : ℕ} : Slots m n → (Space d×ArraySpace m d) →L[ℝ] Tape (Space d) n
  | .root k => (ContinuousLinearMap.fst ℝ _ _).prod (peek k)
  | .next r w g => r.pack.prod ((peek w).prod (peek g))

def Slots.fill {m n d : ℕ} : Slots m n → Tape (Space d) n →L[ℝ] (Space d×ArraySpace m d)
  | .root k => (ContinuousLinearMap.fst ℝ _ _).prod ((lift (basis k)).comp (ContinuousLinearMap.snd ℝ _ _))
  | .next r w g =>
    (r.fill.comp (ContinuousLinearMap.fst ℝ _ _)) +
      ((atom w).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
       (atom g).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

private theorem not_mem_split {α : Type*} (a b : α) (l : List α) (h : a ∉ b::l) : a ≠ b ∧ a ∉ l :=
  ⟨fun e => h (List.mem_cons.mpr (Or.inl e)),fun c => h (List.mem_cons.mpr (Or.inr c))⟩

theorem pack_atom_zero {m n d : ℕ} (r : Slots m n) (k : Fin m) (hk : k ∉ r.rows) (y : Space d) :
    r.pack (atom k y) = 0 := by
  induction r with
  | root j =>
    have hj : j ≠ k := fun h => hk (by simp [Slots.rows,h])
    change (0,peek j (atom k y)) = _
    simp [peek_atom,hj]
    rfl
  | next r w g ih =>
    have h := not_mem_split _ _ _ hk
    have h' := not_mem_split _ _ _ h.2
    change (r.pack (atom k y),peek w (atom k y),peek g (atom k y)) = _
    simp [ih h'.2,peek_atom,Ne.symm h.1,Ne.symm h'.1]
    rfl

theorem peek_fill_zero {m n d : ℕ} (r : Slots m n) (k : Fin m) (hk : k ∉ r.rows) (y : Tape (Space d) n) :
    peek k (r.fill y) = 0 := by
  induction r with
  | root j =>
    have hj : k ≠ j := fun h => hk (by simp [Slots.rows,h])
    change peek k (atom j y.2) = _
    simp [peek_atom,hj]
  | next r w g ih =>
    have h := not_mem_split _ _ _ hk
    have h' := not_mem_split _ _ _ h.2
    change peek k (r.fill y.1 + (atom w y.2.1 + atom g y.2.2)) = _
    rw [map_add,map_add,ih h'.2 y.1]
    simp [peek_atom,h.1,h'.1]

/-- Projection and reinsertion of all traced physical blocks are
literal continuous linear split maps if the row list is nodup. -/
theorem pack_fill {m n d : ℕ} (r : Slots m n) (hr : r.rows.Nodup) :
    (r.pack (d:=d)).comp r.fill = ContinuousLinearMap.id ℝ (Tape (Space d) n) := by
  apply ContinuousLinearMap.ext
  induction r with
  | root k =>
    intro z
    change (z.1,peek k (atom k z.2)) = z
    simp [peek_atom]
    rfl
  | next r w g ih =>
    intro z
    have h := List.nodup_cons.mp hr
    have h' := List.nodup_cons.mp h.2
    have hw := not_mem_split _ _ _ h.1
    change (r.pack (r.fill z.1+(atom w z.2.1+atom g z.2.2)),
       peek w (r.fill z.1+(atom w z.2.1+atom g z.2.2)),
       peek g (r.fill z.1+(atom w z.2.1+atom g z.2.2))) = z
    have hmem (u : Tape (Space d) _) : r.pack (r.fill u) = u := ih h'.2 u
    simp only [map_add,hmem,pack_atom_zero r w hw.2,pack_atom_zero r g h'.1,
      peek_fill_zero r w hw.2,peek_fill_zero r g h'.1,peek_atom,hw.1,Ne.symm hw.1,↓reduceIte,
      add_zero,zero_add]
    rfl
end
end ColdStartV13.VisitNativeTraceRead
#print axioms ColdStartV13.VisitNativeTraceRead.pack_fill