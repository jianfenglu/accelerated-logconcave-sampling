import ColdStartV13.VisitScaledLocalStack

namespace ColdStartV13.VisitStackAffineCenter
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitStackDisplacement
open scoped NNReal BigOperators

noncomputable section

variable {I X A S : Type*}
  [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- In the true scaled tape coordinates the factor r attached to each
ancestor read cancels against r in the underlying center formula. -/
theorem scaled_center_norm (w r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hw : ∀ i, |w i| ≤ r i) :
    let C : (X×(I→X)) →L[ℝ] X :=
      (ContinuousLinearMap.fst ℝ X (I→X)) +
      (weightedCLM (fun i => w i/r i)).comp (ContinuousLinearMap.snd ℝ X (I→X))
    ‖C‖ ≤ 1+Fintype.card I := by
  intro C
  have hW : ‖weightedCLM (E:=X) (fun i => w i/r i)‖ ≤ (Fintype.card I:ℝ) := by
    refine (weighted_norm _).trans ?_
    calc
      _ ≤ ∑ _ : I, (1:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_div,abs_of_pos (hr i)]
        exact (div_le_one (hr i)).mpr (hw i)
      _ = _ := by simp
  calc
    ‖C‖ ≤ ‖ContinuousLinearMap.fst ℝ X (I→X)‖ +
          ‖(weightedCLM (E:=X) (fun i => w i/r i)).comp (ContinuousLinearMap.snd ℝ X (I→X))‖ :=
      norm_add_le _ _
    _ ≤ 1+(Fintype.card I:ℝ) := by
      apply add_le_add (ContinuousLinearMap.norm_fst_le ℝ X (I→X))
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ X (I→X))).trans hW

/-- A row composed with its actual affine center and readout, followed
by scaled reinsertion. No nonlinear norm estimate on the prefix map is
hidden here: this lemma is a stage estimate in fixed native coordinates. -/
theorem scaled_update_displacement (C : S →L[ℝ] X) (R : S →L[ℝ] A) (I₀ : A →L[ℝ] S)
    (f : X×A → A) (r : ℝ) {ε K : NNReal}
    (hf : LipschitzWith ε f) (hC : ‖C.prod R‖ ≤ (K:ℝ)) :
    LipschitzWith (‖I₀‖₊*‖r‖₊*(ε*K))
      (displacement (fun x => x + I₀ (r • f (C x,R x)))) := by
  let L := C.prod R
  have hL : LipschitzWith K L := L.lipschitzWith.weaken (NNReal.coe_le_coe.mp hC)
  have hS : LipschitzWith ‖r‖₊ (fun y : A => r • y) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
    exact le_rfl
  have hO := I₀.lipschitzWith.comp (hS.comp (hf.comp hL))
  change LipschitzWith (‖I₀‖₊*‖r‖₊*(ε*K))
    (displacement (fun x => x + I₀ (r • f (L x))))
  have he : displacement (fun x => x + I₀ (r • f (L x))) =
      I₀ ∘ (fun y : A => r • y) ∘ f ∘ L := by
    funext x
    change x + I₀ (r • f (L x)) - x = I₀ (r • f (L x))
    abel
  rw [he]
  convert hO using 1
  ring

#print axioms scaled_center_norm
#print axioms scaled_update_displacement

end
end ColdStartV13.VisitStackAffineCenter
