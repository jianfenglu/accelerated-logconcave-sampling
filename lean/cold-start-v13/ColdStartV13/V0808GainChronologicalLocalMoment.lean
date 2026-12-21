import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLocalCost
import ColdStartV13.V0808GainChronologicalPositionSum
import ColdStartV13.VisitStackTestedHilbertPrice

/-! Actual centre-vector ℓ² moment from the finite marked sum. The
factor is the path length, not the number of labels in the full tree. -/
namespace ColdStartV13.V0808GainChronologicalLocalMoment
open MeasureTheory Finset
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.V0808GainChronologicalPositionSum (localSum)
open ColdStartV13.V0808GainChronologicalLocalCost (localCost)
open scoped BigOperators ENNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

def centreIndex : {n : ℕ}→Fin n→ReadIdx n
  | 0, j => Fin.elim0 j
  | n+1, j => Fin.lastCases (.inr none) (fun i=>.inl (centreIndex (n:=n) i)) j

private theorem centre_castSucc (j : Fin n) :
    centreIndex j.castSucc=Sum.inl (centreIndex j) := by
  change Fin.lastCases (motive:=fun _=>ReadIdx (n+1)) (Sum.inr none)
    (fun i=>Sum.inl (centreIndex i)) j.castSucc=Sum.inl (centreIndex j)
  exact Fin.lastCases_castSucc (motive:=fun _=>ReadIdx (n+1))
    (last:=Sum.inr none) (cast:=fun i=>Sum.inl (centreIndex i)) j

private theorem centre_last :
    centreIndex (Fin.last n)=(Sum.inr none : ReadIdx (n+1)) := by
  change Fin.lastCases (motive:=fun _=>ReadIdx (n+1)) (Sum.inr none)
    (fun i=>Sum.inl (centreIndex i)) (Fin.last n)=Sum.inr none
  exact Fin.lastCases_last (motive:=fun _=>ReadIdx (n+1))
    (last:=Sum.inr none) (cast:=fun i=>Sum.inl (centreIndex i))

theorem vector_eq (m : ReadIdx n→X) : localSum m=∑ j : Fin n,m (centreIndex j) := by
  induction n with
  | zero => simp [localSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [localSum,centre_castSucc,centre_last]
    exact congrArg (fun z : X=>z+m (.inr none)) (ih (fun j : ReadIdx n=>m (.inl j)))

theorem pointwise (m : ReadIdx n→X) :
    ‖localSum m‖^2≤(n:ℝ)*∑ j : Fin n,‖m (centreIndex j)‖^2 := by
  rw [vector_eq]
  simpa using VisitStackTestedHilbertPrice.tested_column_sum (fun _ : Fin n=>(1:ℝ))
    (fun j=>m (centreIndex j))

theorem sum_le_localCost {Y : Type*} [MeasurableSpace Y] (Γ : Measure Y)
    (m : ReadIdx n→Y→X) :
    (∑ j : Fin n,∫⁻ y,ENNReal.ofReal (‖m (centreIndex j) y‖^2) ∂Γ)≤localCost m Γ := by
  induction n with
  | zero => simp [localCost]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [centre_castSucc,centre_last,localCost]
    let term (j : Option Bool) : ℝ≥0∞ := ∫⁻ y,ENNReal.ofReal (‖m (.inr j) y‖^2) ∂Γ
    have hlast : term none ≤ ∑ j : Option Bool,term j := by
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_right zero_le
    exact add_le_add (ih (fun j : ReadIdx n=>m (.inl j))) hlast

theorem actual {Y : Type*} [MeasurableSpace Y] (Γ : Measure Y)
    (m : ReadIdx n→Y→X) (hm : ∀ j,Measurable (m j)) :
    (∫⁻ y,ENNReal.ofReal (‖localSum (fun j=>m j y)‖^2) ∂Γ)≤
      (n:ℝ≥0∞)*localCost m Γ := by
  let F := fun y=>∑ j : Fin n,ENNReal.ofReal (‖m (centreIndex j) y‖^2)
  have hF : Measurable F :=
    Finset.measurable_sum _ (fun j _=>((hm (centreIndex j)).norm.pow_const 2).ennreal_ofReal)
  calc
    _ ≤ ∫⁻ y,(n:ℝ≥0∞)*F y ∂Γ := by
      apply lintegral_mono
      intro y
      have h := ENNReal.ofReal_le_ofReal (pointwise (fun j=>m j y))
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_natCast] at h
      exact h
    _ = (n:ℝ≥0∞)*∑ j : Fin n,∫⁻ y,ENNReal.ofReal (‖m (centreIndex j) y‖^2) ∂Γ := by
      rw [lintegral_const_mul _ hF]
      unfold F
      rw [lintegral_finsetSum _ (fun j _=>((hm (centreIndex j)).norm.pow_const 2).ennreal_ofReal)]
    _ ≤ _ := mul_le_mul_right (sum_le_localCost Γ m) _

end
end ColdStartV13.V0808GainChronologicalLocalMoment
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLocalMoment.actual
#print axioms ColdStartV13.V0808GainChronologicalLocalMoment.actual
