import ColdStartV13.VisitStackProgramRoutes
import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ColdStartV13.VisitStackArrayRows
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes
noncomputable section

def Idx : ℕ→Type
  | 0 => Unit
  | n+1 => Idx n ⊕ Bool

instance idxFinite (n : ℕ) : Fintype (Idx n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Idx n ⊕ Bool))

theorem idx_card (n : ℕ) : Fintype.card (Idx n)=2*n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Idx n ⊕ Bool)=_
    rw [Fintype.card_sum,ih,Fintype.card_bool]
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def read : {n : ℕ}→Idx n→Array E n→L[ℝ]E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | n+1, .inl i => (read i).comp (ContinuousLinearMap.fst ℝ (Array E n) (E×E))
  | n+1, .inr false => (ContinuousLinearMap.fst ℝ E E).comp
      (ContinuousLinearMap.snd ℝ (Array E n) (E×E))
  | n+1, .inr true => (ContinuousLinearMap.snd ℝ E E).comp
      (ContinuousLinearMap.snd ℝ (Array E n) (E×E))

theorem read_le {n : ℕ} (i : Idx n) (a : Array E n) : ‖read i a‖≤‖a‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | inl i => exact (ih i a.1).trans (norm_fst_le a)
    | inr b =>
      cases b with
      | false => exact (norm_fst_le a.2).trans (norm_snd_le a)
      | true => exact (norm_snd_le a.2).trans (norm_snd_le a)

theorem max_le_all_rows {n : ℕ} (a : Array E n) (M : ℝ) (h : ∀ i : Idx n, ‖read i a‖≤M) :
    ‖a‖≤M := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    change max ‖a.1‖ (max ‖a.2.1‖ ‖a.2.2‖)≤M
    exact max_le (ih a.1 (fun i=>h (.inl i))) (max_le (h (.inr false)) (h (.inr true)))

def fromRows : {n : ℕ}→(Idx n→E)→Array E n
  | 0, w => w ()
  | _n+1, w => (fromRows (fun i=>w (.inl i)),(w (.inr false),w (.inr true)))

theorem read_fromRows {n : ℕ} (w : Idx n→E) (i : Idx n) : read i (fromRows w)=w i := by
  induction n with
  | zero => cases i; rfl
  | succ n ih =>
    cases i with
    | inl i => exact ih _ i
    | inr b => cases b <;> rfl

theorem fromRows_read {n : ℕ} (a : Array E n) : fromRows (fun i=>read i a)=a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fromRows (fun i=>read i a.1),(a.2.1,a.2.2))=a
    rw [ih a.1]
    exact Prod.ext rfl rfl

/-- The squared Euclidean row energy controls the product maximum
and is controlled by the number of physical rows times that maximum.
Neither direction charges the single-row coordinate dimension. -/
theorem energy_compare {n : ℕ} (a : Array E n) :
    ‖a‖^2≤(∑ i : Idx n,‖read i a‖^2) ∧
      (∑ i : Idx n,‖read i a‖^2)≤(2*(n:ℝ)+1)*‖a‖^2 := by
  have hsum : 0≤(∑ i : Idx n,‖read i a‖^2) := sum_nonneg fun _ _=>sq_nonneg _
  constructor
  · have hmax : ‖a‖≤Real.sqrt (∑ i : Idx n,‖read i a‖^2) := by
      apply max_le_all_rows
      intro i
      apply (Real.le_sqrt (norm_nonneg _) hsum).mpr
      exact single_le_sum (fun j _=>sq_nonneg ‖read j a‖) (mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hmax 2).trans_eq (Real.sq_sqrt hsum)
  · calc
      _ ≤ ∑ _ : Idx n,‖a‖^2 :=
        sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (read_le i a) 2
      _ = _ := by simp [idx_card]

#print axioms energy_compare
end
end ColdStartV13.VisitStackArrayRows
