import ColdStartV13.VisitStackScaledObservedRead
import ColdStartV13.VisitStackLagIntegrated

namespace ColdStartV13.VisitStackScaledReadRows
open Finset ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ReadIdx : ℕ→Type
  | 0=>Bool
  | n+1=>ReadIdx n ⊕ Option Bool

instance readIdxFinite (n : ℕ) : Fintype (ReadIdx n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ReadIdx n⊕Option Bool))

theorem readIdx_card (n : ℕ) : Fintype.card (ReadIdx n)=3*n+2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (ReadIdx n ⊕ Option Bool)=_
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_bool,ih]
    omega

/-- Every coordinate read is a physical tested row. A local
triple contributes its true center and the two radius-paid marks. -/
def takeRead : {n : ℕ}→ReadIdx n→Reads E n→L[ℝ]E
  | 0,false=>ContinuousLinearMap.fst ℝ E E
  | 0,true=>ContinuousLinearMap.snd ℝ E E
  | n+1,.inl i=>(takeRead i).comp (ContinuousLinearMap.fst ℝ (Reads E n) (E×(E×E)))
  | n+1,.inr none=>(ContinuousLinearMap.fst ℝ E (E×E)).comp
    (ContinuousLinearMap.snd ℝ (Reads E n) (E×(E×E)))
  | n+1,.inr (some false)=>(ContinuousLinearMap.fst ℝ E E).comp
    ((ContinuousLinearMap.snd ℝ E (E×E)).comp
      (ContinuousLinearMap.snd ℝ (Reads E n) (E×(E×E))))
  | n+1,.inr (some true)=>(ContinuousLinearMap.snd ℝ E E).comp
    ((ContinuousLinearMap.snd ℝ E (E×E)).comp
      (ContinuousLinearMap.snd ℝ (Reads E n) (E×(E×E))))

theorem takeRead_le {n : ℕ} (i : ReadIdx n) (z : Reads E n) : ‖takeRead i z‖≤‖z‖ := by
  induction n with
  | zero =>
    change E×E at z
    cases i with
    | false => exact norm_fst_le z
    | true => exact norm_snd_le z
  | succ n ih =>
    cases i with
    | inl i => exact (ih i z.1).trans (norm_fst_le z)
    | inr i =>
      cases i with
      | none => exact (norm_fst_le z.2).trans (norm_snd_le z)
      | some b =>
        cases b with
        | false => exact (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
        | true => exact (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))

theorem coordinate_price {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (D : X→L[ℝ]Reads E n) {C : ℝ} (hD : ‖D‖≤C) :
    (∑ i : ReadIdx n,‖(takeRead i).comp D‖^2)≤(3*(n:ℝ)+2)*C^2 := by
  have hp (i : ReadIdx n) : ‖(takeRead i).comp D‖≤C := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hD)
    intro v
    exact (takeRead_le i (D v)).trans ((D.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
  calc
    _ ≤ ∑ _ : ReadIdx n,C^2 :=
      sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hp i) 2
    _ = _ := by simp [readIdx_card]

#print axioms coordinate_price
end
end ColdStartV13.VisitStackScaledReadRows
