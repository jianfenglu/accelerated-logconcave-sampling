import ColdStartV13.ClockProductRows

/-! Two matrix-endpoint split controls for parameter derivatives;
the derivative labels are always carried, not contracted. -/
namespace ColdStartV13.ClockMatrixEndpoint
open Finset ColdStartV13.CumulantMajorant ColdStartV13.ImplicitRowTensorSlots
open scoped BigOperators
noncomputable section

variable {I A B D : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype D]

def inputRows (M : D→I→I→ℝ) : D×I→I→ℝ := fun u j=>M u.1 u.2 j
def outputRows (M : D→I→I→ℝ) : D×I→I→ℝ := fun u j=>M u.1 j u.2
def Both (M : D→I→I→ℝ) (c : ℝ) : Prop :=
  splitBound (inputRows M) c ∧ splitBound (outputRows M) c

def bankGraded (M : A→I→I→ℝ) (N : B→I→I→ℝ) : A×B→I→I→ℝ :=
  fun ij i k => ∑ j,M ij.1 i j*N ij.2 j k

def transpose (M : D→I→I→ℝ) : D→I→I→ℝ := fun u i j=>M u j i

theorem Both.transpose {M : D→I→I→ℝ} {c : ℝ} (h : Both M c) :
    Both (transpose M) c := ⟨h.2,h.1⟩

theorem Both.mono {M : D→I→I→ℝ} {a b : ℝ} (h : Both M a) (hab : a≤b) :
    Both M b := by
  constructor <;> intro x y
  · exact (h.1 x y).trans (by gcongr)
  · exact (h.2 x y).trans (by gcongr)

theorem Both.reindex {E : Type*} [Fintype E] {M : D→I→I→ℝ} (e : E≃D) {c : ℝ} (h : Both M c) :
    Both (fun u i j=>M (e u) i j) c := by
  constructor
  · exact splitBound_reindex h.1 (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)
  · exact splitBound_reindex h.2 (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)

omit [Fintype A] [Fintype B] in
private theorem product_action (M : A→I→I→ℝ) (N : B→I→I→ℝ)
    (z : I→ℝ) (a : A) (b : B) (i : I) :
    action (inputRows (bankGraded M N)) z ((a,b),i) =
      action (inputRows M) (fun j => action (inputRows N) z (b,j)) (a,i) := by
  unfold action inputRows bankGraded
  simp_rw [sum_mul,mul_sum,mul_assoc]
  exact sum_comm

/-- Composition along the middle matrix index consumes only its
one endpoint split. Both lists of derivative slots are carried. -/
theorem inputRows_product {M : A→I→I→ℝ} {N : B→I→I→ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hM : splitBound (inputRows M) a) (hN : splitBound (inputRows N) b) :
    splitBound (inputRows (bankGraded M N)) (a*b) := by
  apply splitBound_of_energyBound (mul_nonneg ha hb)
  intro z
  have H (v : B) := energyBound_of_splitBound ha hM (fun j=>action (inputRows N) z (v,j))
  have HN := energyBound_of_splitBound hb hN z
  unfold energy at H HN ⊢
  simp only [Fintype.sum_prod_type,product_action] at H HN ⊢
  rw [sum_comm]
  calc
    _ ≤ ∑ v : B,a^2*∑ j,(action (inputRows N) z (v,j))^2 := sum_le_sum (fun v _=>H v)
    _ ≤ _ := by
      rw [← mul_sum,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left HN (sq_nonneg a) |>.trans_eq (by ring)

theorem Both.product {M : A→I→I→ℝ} {N : B→I→I→ℝ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hM : Both M a) (hN : Both N b) :
    Both (bankGraded M N) (a*b) := by
  refine ⟨inputRows_product ha hb hM.1 hN.1,?_⟩
  have hY := inputRows_product hb ha hN.transpose.1 hM.transpose.1
  have hp := splitBound_reindex hY (Equiv.prodCongr (Equiv.prodComm A B) (Equiv.refl I))
    (Equiv.refl I)
  rw [mul_comm b a] at hp
  convert hp using 1
  funext p k
  change (∑ j,M p.1.1 k j*N p.1.2 j p.2)=(∑ j,N p.1.2 j p.2*M p.1.1 k j)
  exact sum_congr rfl (fun i _=>mul_comm _ _)


private theorem split_add {S T : Type*} [Fintype S] [Fintype T]
    {M N : S→T→ℝ} {a b : ℝ} (hM : splitBound M a) (hN : splitBound N b) :
    splitBound (fun i j=>M i j+N i j) (a+b) := by
  intro x y
  have he (i : S) : action (fun i j=>M i j+N i j) y i=action M y i+action N y i := by
    unfold action
    simp only [add_mul,sum_add_distrib]
  simp_rw [he,mul_add,sum_add_distrib]
  calc
    _ ≤ |∑ i,x i*action M y i|+|∑ i,x i*action N y i| := abs_add_le _ _
    _ ≤ _ := (add_le_add (hM x y) (hN x y)).trans_eq (by ring)

theorem Both.add {M N : D→I→I→ℝ} {a b : ℝ} (hM : Both M a) (hN : Both N b) :
    Both (fun d i j=>M d i j+N d i j) (a+b) :=
  ⟨split_add hM.1 hN.1,split_add hM.2 hN.2⟩

theorem Both.zero : Both (fun _ : D=>fun _ _ : I=>(0:ℝ)) 0 := by
  constructor <;> intro x y <;> simp [inputRows,outputRows,action]

theorem Both.smul {M : D→I→I→ℝ} {a : ℝ} (hM : Both M a) (v : ℝ) :
    Both (fun d i j=>v*M d i j) (|v| * a) := by
  have hh {M : D×I→I→ℝ} (h : splitBound M a) :
      splitBound (fun d i=>v*M d i) (|v| * a) := by
    intro x y
    have he (p : D×I) : action (fun d i=>v*M d i) y p=v*action M y p := by
      unfold action
      simp only [mul_assoc,mul_sum]
    simp_rw [he,mul_left_comm (x _) v,← mul_sum,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h x y) (abs_nonneg v)).trans_eq (by ring)
  exact ⟨hh hM.1,hh hM.2⟩

theorem Both.listSum {α : Type*} (l : List α) (M : α→D→I→I→ℝ) (b : α→ℝ)
    (h : ∀ i∈l,Both (M i) (b i)) :
    Both (fun d i j=> (l.map (fun k=>M k d i j)).sum) (l.map b).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact Both.zero
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h k List.mem_cons_self).add (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))

end
end ColdStartV13.ClockMatrixEndpoint
#print axioms ColdStartV13.ClockMatrixEndpoint.Both.product
