import ColdStartV13.VisitStackVaryingPrice

namespace ColdStartV13.VisitStackUnscaledSum
open ColdStartV13.VisitStackDisplacement ColdStartV13.VisitStackVaryingPrice
open scoped NNReal

noncomputable section

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]

structure ReadStage (S U : Type*) where
  update : S→S
  read : S→U
  scaledCost : NNReal
  readCost : NNReal

def scaledStages (xs : List (ReadStage S U)) : List ((S→S)×NNReal) :=
  xs.map fun t => (t.update,t.scaledCost)

def readBudget (xs : List (ReadStage S U)) : NNReal :=
  (xs.map ReadStage.readCost).sum

def unscaledDisplacement : List (ReadStage S U) → S→U
  | [], _ => 0
  | a::as, x => a.read (stack (maps (scaledStages as)) x) + unscaledDisplacement as x

theorem prefix_update_lip (xs : List ((S→S)×NNReal))
    (h : ∀ x∈xs,LipschitzWith x.2 (displacement x.1)) (hs : stageSum xs≤1) :
    LipschitzWith 3 (stack (maps xs)) := by
  have hD := small_total_lip xs h hs
  have hU := map_lip_of_displacement hD
  have h₁ : 1+2*stageSum xs ≤ (3:NNReal) := by
    calc
      _ ≤ 1+2*(1:NNReal) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = _ := by norm_num
  exact hU.weaken h₁

/-- Sum unscaled readout displacements along an actually updated
scaled tape. This preserves a first-derivative price in the mixed
scaled-input/unscaled-output variable, without ever charging the
inverse of the smallest radius. -/
theorem unscaled_displacement_lip (xs : List (ReadStage S U))
    (hUpdate : ∀ t∈xs, LipschitzWith t.scaledCost (displacement t.update))
    (hRead : ∀ t∈xs, LipschitzWith t.readCost t.read)
    (hSmall : stageSum (scaledStages xs) ≤ 1) :
    LipschitzWith (3*readBudget xs) (unscaledDisplacement xs) := by
  induction xs with
  | nil => simp [readBudget,unscaledDisplacement]
  | cons t ts ih =>
    have hTail : stageSum (scaledStages ts) ≤ 1 := by
      change t.scaledCost + stageSum (scaledStages ts) ≤ 1 at hSmall
      exact (le_add_of_nonneg_left zero_le).trans hSmall
    have hUp (x) (hx : x ∈ scaledStages ts) : LipschitzWith x.2 (displacement x.1) := by
      rw [scaledStages,List.mem_map] at hx
      obtain ⟨z,hz,rfl⟩ := hx
      exact hUpdate z (List.mem_cons_of_mem t hz)
    have hU := prefix_update_lip (scaledStages ts) hUp hTail
    have hR := (hRead t List.mem_cons_self).comp hU
    have hTailR := ih (fun z hz => hUpdate z (List.mem_cons_of_mem t hz))
      (fun z hz => hRead z (List.mem_cons_of_mem t hz)) hTail
    have h := hR.add hTailR
    change LipschitzWith (3*(t.readCost+readBudget ts))
      (fun x => t.read (stack (maps (scaledStages ts)) x)+unscaledDisplacement ts x)
    have he : t.readCost*3+3*readBudget ts = 3*(t.readCost+readBudget ts) := by ring
    rw [he] at h
    exact h

variable [NormedSpace ℝ S] [NormedSpace ℝ U]

theorem unscaled_displacement_derivative (xs : List (ReadStage S U))
    (hUpdate : ∀ t∈xs, LipschitzWith t.scaledCost (displacement t.update))
    (hRead : ∀ t∈xs, LipschitzWith t.readCost t.read) (hSmall : stageSum (scaledStages xs) ≤ 1)
    (x : S) (hD : DifferentiableAt ℝ (unscaledDisplacement xs) x) :
    ‖fderiv ℝ (unscaledDisplacement xs) x‖ ≤ 3*(readBudget xs:ℝ) := by
  simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using
    hD.hasFDerivAt.le_of_lipschitz (unscaled_displacement_lip xs hUpdate hRead hSmall)

#print axioms unscaled_displacement_lip
#print axioms unscaled_displacement_derivative
end
end ColdStartV13.VisitStackUnscaledSum
