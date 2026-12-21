import ColdStartV13.VisitOuterArithmetic
import ColdStartV13.StandardAxiomAudit

/-! Exact scalar support of the executable positive length draw, without
a transport selection or a time-indexed clock construction. -/
namespace ColdStartV13.KineticSourceClockSelector
open Set ColdStartV13.VisitOuterArithmetic
noncomputable section

theorem sampleLength_mem_Ico (g₁ g₂ : ℝ) : sampleLength (1/16) g₁ g₂ ∈ Ico (1/32) (1/16) := by
  let e := (g₁^2+g₂^2)/2
  have he : 0 ≤ e := by unfold e; positivity
  have hp : 0 < 1+e := by linarith
  have ht : e/(1+e) < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have ht' : Real.sqrt (e/(1+e)) < 1 := by
    have hsq := Real.sq_sqrt (div_nonneg he hp.le)
    have hnn := Real.sqrt_nonneg (e/(1+e))
    nlinarith
  have hnn := Real.sqrt_nonneg (e/(1+e))
  change 1/32 ≤ (1/16)/2*(1+Real.sqrt (e/(1+e))) ∧
    (1/16)/2*(1+Real.sqrt (e/(1+e))) < 1/16
  constructor <;> linarith

theorem exists_sampleLength_eq {s : ℝ} (hs : s ∈ Ico (1/32 : ℝ) (1/16)) :
    ∃ g : ℝ×ℝ, sampleLength (1/16) g.1 g.2 = s := by
  let t := 32*s-1
  have ht₀ : 0 ≤ t := by unfold t; linarith [hs.1]
  have ht₁ : t < 1 := by unfold t; linarith [hs.2]
  have hd : 0 < 1-t^2 := by nlinarith
  let e := t^2/(1-t^2)
  have he : 0 ≤ e := div_nonneg (sq_nonneg _) hd.le
  have heq : e/(1+e) = t^2 := by
    apply (div_eq_iff (by positivity : 1+e ≠ 0)).2
    dsimp [e]
    field_simp [ne_of_gt hd]
    ring
  refine ⟨(Real.sqrt (2*e),0),?_⟩
  unfold sampleLength
  dsimp only
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*e)]
  have hcalc : (2*e+(0:ℝ)^2)/2 = e := by ring
  rw [hcalc, heq, Real.sqrt_sq ht₀]
  unfold t
  ring

end
end ColdStartV13.KineticSourceClockSelector

#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.sampleLength_mem_Ico
#assert_standard_axioms ColdStartV13.KineticSourceClockSelector.exists_sampleLength_eq
