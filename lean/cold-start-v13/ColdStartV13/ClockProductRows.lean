import ColdStartV13.ClockDivergenceSobolev
import ColdStartV13.V13GainProductSobolev

/-! All-order frozen-coefficient Leibniz expansion with exact separation
of derivative coordinates across the two factors. -/
namespace ColdStartV13.ClockProductRows
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockDivergenceSobolev ColdStartV13.V13GainProductCaps
open ColdStartV13.V13GainProductSobolev ColdStartV13.CumulantMajorant
open MeasureTheory Finset
open private ColdStartV13.V13GainProductSobolev.d_prod ColdStartV13.V13GainProductSobolev.d_sum
  from ColdStartV13.V13GainProductSobolev
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth
  ColdStartV13.GaussianSobolevGrowth.scaled_partial_list_sum
  from ColdStartV13.GaussianSobolevGrowth
noncomputable section

/-- Ordered derivative allocation: choose left or right separately
for each slot, then use a bijective coordinate separation. -/
structure Allocation (ι : Type*) (n : ℕ) where
  left : ℕ
  right : ℕ
  length_eq : left+right=n
  split : (Fin n→ι) ≃ (Fin left→ι)×(Fin right→ι)

variable {ι : Type*}

def leftAllocation {n : ℕ} (p : Allocation ι n) : Allocation ι (n+1) where
  left := p.left+1
  right := p.right
  length_eq := by have he := p.length_eq; omega
  split :=
    { toFun := fun d => (Fin.cons (d 0) (p.split (Fin.tail d)).1, (p.split (Fin.tail d)).2)
      invFun := fun r => Fin.cons (r.1 0) (p.split.symm (Fin.tail r.1,r.2))
      left_inv := fun d => by simp only [Fin.cons_zero,Fin.tail_cons,Prod.eta,Equiv.symm_apply_apply,
        Fin.cons_self_tail]
      right_inv := fun r => by simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply,Fin.cons_self_tail] }

def rightAllocation {n : ℕ} (p : Allocation ι n) : Allocation ι (n+1) where
  left := p.left
  right := p.right+1
  length_eq := by have he := p.length_eq; omega
  split :=
    { toFun := fun d => ((p.split (Fin.tail d)).1,Fin.cons (d 0) (p.split (Fin.tail d)).2)
      invFun := fun r => Fin.cons (r.2 0) (p.split.symm (r.1,Fin.tail r.2))
      left_inv := fun d => by simp only [Fin.cons_zero,Fin.tail_cons,Prod.eta,Equiv.symm_apply_apply,
        Fin.cons_self_tail]
      right_inv := fun r => by simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply,Fin.cons_self_tail] }

def emptyAllocation : Allocation ι 0 where
  left := 0
  right := 0
  length_eq := rfl
  split :=
    { toFun := fun d => (d,d)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun r => Prod.ext rfl (Subsingleton.elim r.1 r.2) }

def allocations : (n : ℕ) → List (Allocation ι n)
  | 0 => [emptyAllocation]
  | n+1 => (allocations n).map leftAllocation ++ (allocations n).map rightAllocation

private theorem left_split (n : ℕ) (p : Allocation ι n) (d : Fin (n+1)→ι) :
    (leftAllocation p).split d = (Fin.cons (d 0) (p.split (Fin.tail d)).1,(p.split (Fin.tail d)).2) :=
  rfl

private theorem right_split (n : ℕ) (p : Allocation ι n) (d : Fin (n+1)→ι) :
    (rightAllocation p).split d = ((p.split (Fin.tail d)).1,Fin.cons (d 0) (p.split (Fin.tail d)).2) :=
  rfl

/-- Exact weighted count of derivative allocations. Each right
derivative can carry a separate small weight; high-order product
estimates need not pay 2^n at each clock iteration. -/
theorem allocations_weight (n : ℕ) (q : ℝ) :
    ((allocations (ι:=ι) n).map (fun p=>q^p.right)).sum=(1+q)^n := by
  induction n with
  | zero => simp [allocations,emptyAllocation]
  | succ n ih =>
    simp only [allocations,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      leftAllocation,rightAllocation,pow_succ',List.sum_map_mul_left,ih]
    ring

variable [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

def jet (ρ : ℝ) {n : ℕ} (d : Fin n→ι) (f : V ι→ℝ) : V ι→ℝ :=
  scaledDerivatives ρ (List.ofFn d) f

private theorem jet_smooth (ρ : ℝ) {n : ℕ} (d : Fin n→ι) (f : V ι→ℝ)
    (hf : ContDiff ℝ sm∞ f) : ContDiff ℝ sm∞ (jet ρ d f) :=
  ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ hf

private theorem jet_succ (ρ : ℝ) {n : ℕ} (d : Fin (n+1)→ι) (f : V ι→ℝ) :
    jet ρ d f = D ρ (d 0) (jet ρ (Fin.tail d) f) := by
  simp only [jet,List.ofFn_succ,scaledDerivatives]
  rfl

def term (ρ : ℝ) {n : ℕ} (d : Fin n→ι) (f g : V ι→ℝ) (p : Allocation ι n) : V ι→ℝ :=
  jet ρ (p.split d).1 f * jet ρ (p.split d).2 g

/-- True Leibniz derivative, expanding the ordered derivatives in
every possible left/right assignment without permuting them. -/
theorem product_jet (ρ : ℝ) (n : ℕ) (d : Fin n→ι) (f g : V ι→ℝ)
    (hf : ContDiff ℝ sm∞ f) (hg : ContDiff ℝ sm∞ g) :
    jet ρ d (f*g) = ((allocations n).map (term ρ d f g)).sum := by
  induction n with
  | zero => simp [allocations,emptyAllocation,term,jet,scaledDerivatives]
  | succ n ih =>
    rw [jet_succ,ih]
    have hs : ∀ F ∈ (allocations n).map (term ρ (Fin.tail d) f g), ContDiff ℝ sm∞ F := by
      intro F hF
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hF
      exact (jet_smooth ρ _ _ hf).mul (jet_smooth ρ _ _ hg)
    have hD := ColdStartV13.GaussianSobolevGrowth.scaled_partial_list_sum ρ (d 0) _ hs
    change D ρ (d 0) ((allocations n).map (term ρ (Fin.tail d) f g)).sum =
      (((allocations n).map (term ρ (Fin.tail d) f g)).map (D ρ (d 0))).sum at hD
    rw [hD,List.map_map]
    simp only [allocations,List.map_append,List.map_map,List.sum_append]
    have hterm (p : Allocation ι n) :
        D ρ (d 0) (term ρ (Fin.tail d) f g p) =
          term ρ d f g (leftAllocation p)+term ρ d f g (rightAllocation p) := by
      have h := ColdStartV13.V13GainProductSobolev.d_prod ρ (d 0) (jet ρ (p.split (Fin.tail d)).1 f)
        (jet ρ (p.split (Fin.tail d)).2 g)
        ((jet_smooth ρ _ _ hf).of_le (by simp)) ((jet_smooth ρ _ _ hg).of_le (by simp))
      unfold term
      let L := (p.split (Fin.tail d)).1
      let R := (p.split (Fin.tail d)).2
      change D ρ (d 0) (jet ρ L f*jet ρ R g) =
        jet ρ (Fin.cons (d 0) L) f*jet ρ R g+jet ρ L f*jet ρ (Fin.cons (d 0) R) g
      rw [jet_succ ρ _ f,jet_succ ρ _ g]
      rw [show jet ρ L f*jet ρ R g = (fun x => jet ρ L f x*jet ρ R g x) from funext (fun _ => Pi.mul_apply ..)]
      funext y
      simpa only [Fin.cons_zero,Fin.tail_cons,Pi.mul_apply,Pi.add_apply,L,R] using congrFun h y
    simp_rw [Function.comp_def,hterm]
    exact List.sum_map_add ..


def contracted {m : Type*} [Fintype m] (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ) (j : ι) : V ι→ℝ :=
  fun x => ∑ k, A k x*C k j x

def contractedTerm {m : Type*} [Fintype m] (ρ : ℝ) {n : ℕ} (d : Fin n→ι)
    (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ) (j : ι) (p : Allocation ι n) : V ι→ℝ :=
  fun x => ∑ k, term ρ d (A k) (C k j) p x

private theorem jet_sum {m : Type*} [Fintype m] (ρ : ℝ)
    {n : ℕ} (d : Fin n→ι) (f : m→V ι→ℝ) (h : ∀ k,ContDiff ℝ sm∞ (f k)) :
    jet ρ d (fun y => ∑ k,f k y) = fun y => ∑ k,jet ρ d (f k) y := by
  induction n with
  | zero => simp [jet,scaledDerivatives]
  | succ n ih =>
    rw [jet_succ,ih]
    simp_rw [jet_succ ρ d (f _)]
    exact ColdStartV13.V13GainProductSobolev.d_sum ρ (d 0) _
      (fun k => (jet_smooth ρ _ _ (h k)).of_le (by simp))

omit [DecidableEq ι] in
private theorem term_eval_sum {α : Type*} (f : α→V ι→ℝ) (l : List α) (x : V ι) :
    (l.map f).sum x = (l.map fun p => f p x).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]

private theorem sum_lists_swap {α m : Type*} [Fintype m] (l : List α) (f : m→α→ℝ) :
    (∑ k, (l.map (f k)).sum) = (l.map fun p => ∑ k,f k p).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

/-- Operator contraction commutes with the exact ordered product
expansion, producing only those derivative allocations. -/
theorem contracted_jet {m : Type*} [Fintype m] (ρ : ℝ) (n : ℕ) (d : Fin n→ι)
    (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ)
    (hA : ∀ k,ContDiff ℝ sm∞ (A k)) (hC : ∀ k j,ContDiff ℝ sm∞ (C k j)) (j : ι) :
    jet ρ d (contracted A C j) = ((allocations n).map (contractedTerm ρ d A C j)).sum := by
  have hh (k : m) : ContDiff ℝ sm∞ (fun y=> A k y*C k j y) := (hA k).mul (hC k j)
  unfold contracted
  rw [jet_sum ρ d _ hh]
  funext x
  simp only [term_eval_sum]
  unfold contractedTerm
  rw [← sum_lists_swap (allocations n) (fun k p => term ρ d (A k) (C k j) p x)]
  apply sum_congr rfl
  intro k _
  have h := congrFun (product_jet ρ n d (A k) (C k j) (hA k) (hC k j)) x
  rw [show (fun y => A k y*C k j y) = A k*C k j from funext (fun _ => (Pi.mul_apply ..).symm)]
  simpa only [term_eval_sum] using h

omit [DecidableEq ι] in
private theorem sum_split {n : ℕ} (p : Allocation ι n)
    (f : (Fin p.left→ι)→(Fin p.right→ι)→ℝ) :
    (∑ d : Fin n→ι, f (p.split d).1 (p.split d).2) =
      ∑ l,∑ r, f l r := by
  calc
    _ = ∑ x : (Fin p.left→ι)×(Fin p.right→ι), f x.1 x.2 :=
      Fintype.sum_equiv p.split _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

private theorem allocation_pointwise_energy {m : Type*} [Fintype m]
    (ρ : ℝ) {n : ℕ} (p : Allocation ι n) (A : m→V ι→ℝ) (C : m→ι→V ι→ℝ)
    (x : V ι) {c : ℝ} (hc : 0≤c)
    (hC : splitBound (fun k (d : (Fin p.right→ι)×ι) => jet ρ d.1 (C k d.2) x) c) :
    (∑ j,∑ d : Fin n→ι, (contractedTerm ρ d A C j p x)^2) ≤
      c^2*∑ k,∑ l : Fin p.left→ι, (jet ρ l (A k) x)^2 := by
  simp only [contractedTerm,term,Pi.mul_apply]
  have he (j : ι) := sum_split p (fun l r => (∑ k,jet ρ l (A k) x*jet ρ r (C k j) x)^2)
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ l : Fin p.left→ι, energy (fun d : (Fin p.right→ι)×ι =>
            ∑ k,jet ρ l (A k) x*jet ρ d.1 (C k d.2) x) := by
      simp only [energy,Fintype.sum_prod_type]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ l : Fin p.left→ι, c^2*energy (fun k => jet ρ l (A k) x) :=
      sum_le_sum (fun l _ => contracted_row_energy _ _ hc hC)
    _ = _ := by simp only [← mul_sum,energy]; rw [sum_comm]


end
end ColdStartV13.ClockProductRows
#print axioms ColdStartV13.ClockProductRows.allocations_weight
#print axioms ColdStartV13.ClockProductRows.product_jet
#print axioms ColdStartV13.ClockProductRows.contracted_jet
#print axioms ColdStartV13.ClockProductRows.allocation_pointwise_energy
