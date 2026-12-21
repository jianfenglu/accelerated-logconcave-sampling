import ColdStartV13.VisitAncestralStack

namespace ColdStartV13.VisitStackBiLipschitz

open ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ComparisonMomentStep
open ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitTriangularTrace
open scoped NNReal BigOperators

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem read_lip (w : I → ℝ) (f : I → E → E) {a : NNReal}
    (hf : ∀ i, LipschitzWith a (f i)) :
    LipschitzWith (a * ∑ i, ‖w i‖₊) (VisitLocalRankTwoInverse.rowRead w f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm, VisitLocalRankTwoInverse.rowRead, ← Finset.sum_sub_distrib,
    ← smul_sub, NNReal.coe_mul, NNReal.coe_sum]
  calc
    _ ≤ ∑ i, ‖w i • (f i (x i) - f i (y i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖w i‖ * ((a:ℝ)*‖x-y‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (((hf i).norm_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) a.coe_nonneg)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; simp only [coe_nnnorm]; ring

omit [CompleteSpace E] in
private theorem rightTwo_lip (s t : I → ℝ) :
    ∃ K : NNReal, LipschitzWith K
      (fun z : E×(E×E) => VisitLocalRankTwoInverse.rightTwo s t z.1 z.2) := by
  let Y := E×(E×E)
  let X := ContinuousLinearMap.fst ℝ E (E×E)
  let W := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))
  let G := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))
  let R : Y →L[ℝ] (I → E) := ContinuousLinearMap.pi (fun i => X + s i • W + t i • G)
  exact ⟨‖R‖₊, R.lipschitzWith⟩

omit [CompleteSpace E] in
private theorem right_lip (s : I → ℝ) :
    ∃ K : NNReal, LipschitzWith K
      (fun z : E×E => VisitRootMomentumInverse.right s z.1 z.2) := by
  let R : E×E →L[ℝ] (I → E) := ContinuousLinearMap.pi
    (fun i => ContinuousLinearMap.fst ℝ E E + s i • ContinuousLinearMap.snd ℝ E E)
  exact ⟨‖R‖₊, R.lipschitzWith⟩

/-- Joint forward/inverse Lipschitz control for the same rank-one root
observation as the literal initial chart; both use the actual row solve. -/
theorem root_joint_lip (A : I → I → ℝ) (s w : I → ℝ) (f : I → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j))
    (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |VisitRootMomentumInverse.adjusted A s w i j| ≤ (L:ℝ))
    (hc : a*L<1) :
    let e := VisitRootMomentumInverse.momentumEquiv A s w f hf hA hB hc
    ∃ K₁ K₂ : NNReal, LipschitzWith K₁ (fun z : E×E => e z.1 z.2) ∧
      LipschitzWith K₂ (fun z : E×E => (e z.1).symm z.2) := by
  intro e
  obtain ⟨_,hR⟩ := right_lip (E:=E) s
  have hF := solve_lipschitz A f hf hA hc
  have hI := solve_lipschitz _ f hf hB hc
  have hW := read_lip w f hf
  exact ⟨_,_, LipschitzWith.prod_snd.sub (hW.comp (hF.comp hR)),
    LipschitzWith.prod_snd.add (hW.comp (hI.comp hR))⟩

/-- Joint forward/inverse Lipschitz control for the rank-two local
observation, including its dependence on the actual incoming center. -/
theorem local_joint_lip (A : I → I → ℝ) (s t u v : I → ℝ) (f : I → E → E) {a L : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |VisitLocalRankTwoInverse.minusTwo A s t u v i j| ≤ (L:ℝ)) (hc : a*L<1) :
    let e := VisitLocalRankTwoInverse.blockEquiv A s t u v f hf hA hB hc
    ∃ K₁ K₂ : NNReal, LipschitzWith K₁ (fun z : E×(E×E) => e z.1 z.2) ∧
      LipschitzWith K₂ (fun z : E×(E×E) => (e z.1).symm z.2) := by
  intro e
  obtain ⟨_,hR⟩ := rightTwo_lip (E:=E) s t
  have hF := solve_lipschitz A f hf hA hc
  have hI := solve_lipschitz _ f hf hB hc
  have hW := (read_lip u f hf).prodMk (read_lip v f hf)
  exact ⟨_,_, LipschitzWith.prod_snd.add (hW.comp (hF.comp hR)),
    LipschitzWith.prod_snd.sub (hW.comp (hI.comp hR))⟩

variable {S X B : Type*} [NormedAddCommGroup S] [NormedAddCommGroup X] [NormedAddCommGroup B]

/-- The true finite triangular ancestry composition retains the two
global Lipschitz constants; the inverse uses the observed center. -/
theorem extend_lip (e : S ≃ S) (C : S → X) (f : X → B ≃ B)
    {Ke Ki Kc Kf Kb : NNReal}
    (he : LipschitzWith Ke e) (hi : LipschitzWith Ki e.symm) (hC : LipschitzWith Kc C)
    (hF : LipschitzWith Kf (fun z : X×B => f z.1 z.2))
    (hI : LipschitzWith Kb (fun z : X×B => (f z.1).symm z.2)) :
    ∃ K₁ K₂ : NNReal, LipschitzWith K₁ (extend e C f) ∧
      LipschitzWith K₂ (extend e C f).symm := by
  have hf := he.comp (LipschitzWith.prod_fst (α:=S) (β:=B))
  exact ⟨_,_,hf.prodMk (hF.comp ((hC.comp hf).prodMk LipschitzWith.prod_snd)),
    (hi.comp LipschitzWith.prod_fst).prodMk
      (hI.comp ((hC.comp LipschitzWith.prod_fst).prodMk LipschitzWith.prod_snd))⟩

#print axioms root_joint_lip
#print axioms local_joint_lip
#print axioms extend_lip

end
end ColdStartV13.VisitStackBiLipschitz
