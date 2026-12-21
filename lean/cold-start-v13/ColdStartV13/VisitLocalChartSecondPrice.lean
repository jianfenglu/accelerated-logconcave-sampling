import ColdStartV13.VisitFreshRootHigher
import ColdStartV13.VisitStackActualLocalLip
import ColdStartV13.VisitStackInverseSecond

namespace ColdStartV13.VisitLocalChartSecondPrice
open Set MeasureTheory
open ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitLocalRankTwoInverse ColdStartV13.VisitFreshRootHigher
open ColdStartV13.ImplicitInverseHessian ColdStartV13.ClockTableHessian
open scoped NNReal BigOperators ContDiff

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global Hessian control from the actual finite-row contraction,
with the exact margin 1−aL rather than a new smallness hypothesis. -/
theorem solve_price_of_margin {f : I → E → E} {a m L : NNReal} (hf : ∀ i, Price (f i) a m)
    (hsf : ∀ i, ContDiff ℝ 1 (f i)) (A : I → I → ℝ)
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hc : a*L<1) :
    let k := (1-a*L)⁻¹
    Price (solve A f (fun i => (hf i).lip) hrow hc) k (k^3*(L*m)) := by
  intro k
  let R := residual A f
  let T := solve A f (fun i => (hf i).lip) hrow hc
  have hB := feedback_price hf A hrow
  have hId : Price (id : (I→E)→(I→E)) 1 0 :=
    Price.linear (ContinuousLinearMap.id ℝ (I→E)) ContinuousLinearMap.norm_id_le
  have hR : Price R (1+L*a) (L*m) := by
    have hh : R = (id : (I→E)→(I→E)) - feedback A f := by funext d i; rfl
    rw [hh]
    simpa only [zero_add] using hId.sub hB
  have hT : Differentiable ℝ T :=
    (solve_contDiff A f (fun i => (hf i).lip) hsf one_ne_zero hrow hc).differentiable one_ne_zero
  have hTL : LipschitzWith k T := solve_lipschitz A f (fun i => (hf i).lip) hrow hc
  refine ⟨hT,hTL,?_⟩
  exact inverse_derivative_lipschitz (R:=R) (S:=T)
    (fun d => residual_solve A f (fun i => (hf i).lip) hrow hc d)
    (fun d => solve_residual A f (fun i => (hf i).lip) hrow hc d) hR.diff hT hTL hR.dlip

/-- The rank-two local observation and inverse inherit global, finite
first and second derivative prices using their genuine forward and
eliminated rows. -/
theorem blockEquiv_second_price (A : I → I → ℝ) (s t u v : I → ℝ) (f : I → E → E)
    {a m L : NNReal} (hf : ∀ i,Price (f i) a m) (hsf : ∀ i,ContDiff ℝ 1 (f i))
    (hA : ∀ i, ∑ j, |A i j| ≤ (L:ℝ))
    (hB : ∀ i, ∑ j, |minusTwo A s t u v i j| ≤ (L:ℝ)) (hc : a*L<1) :
    let e := blockEquiv A s t u v f (fun i => (hf i).lip) hA hB hc
    ∃ K H : NNReal, Price (fun z : E×(E×E) => e z.1 z.2) K H ∧
      Price (fun z : E×(E×E) => (e z.1).symm z.2) K H := by
  intro e
  let X := ContinuousLinearMap.fst ℝ E (E×E)
  let W := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))
  let G := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E×E))
  let R : E×(E×E) →L[ℝ] (I → E) := ContinuousLinearMap.pi (fun i => X + s i • W + t i • G)
  let P : (I → E) →L[ℝ] E×E := (weightedCLM u).prod (weightedCLM v)
  have hR := Price.linear R (L:=‖R‖₊) (by rfl)
  have hP := Price.linear P (L:=‖P‖₊) (by rfl)
  let Z := ContinuousLinearMap.snd ℝ E (E×E)
  have hZ := Price.linear Z (L:=‖Z‖₊) (by rfl)
  have hY := solve_price_of_margin hf hsf A hA hc
  have hY' := solve_price_of_margin hf hsf (minusTwo A s t u v) hB hc
  have hDiag := diag_price hf
  have hF := hZ.add (hP.comp (hDiag.comp (hY.comp hR)))
  have hI := hZ.sub (hP.comp (hDiag.comp (hY'.comp hR)))
  have hEq (Y : I → E) : P (diagForce f Y) = readPair u v f Y := by
    ext <;> simp [P,weightedCLM,diagForce,readPair,rowRead]
  have hFE : (Z : E×(E×E) → E×E) +
      P ∘ diagForce f ∘ solve A f (fun i => (hf i).lip) hA hc ∘ R =
      fun z : E×(E×E) => e z.1 z.2 := by
    funext z
    change z.2 + P (diagForce f (solve A f (fun i => (hf i).lip) hA hc (R z))) =
      z.2 + readPair u v f (solve A f (fun i => (hf i).lip) hA hc (R z))
    rw [hEq]
  have hIE : (Z : E×(E×E) → E×E) -
      P ∘ diagForce f ∘ solve (minusTwo A s t u v) f (fun i => (hf i).lip) hB hc ∘ R =
      fun z : E×(E×E) => (e z.1).symm z.2 := by
    funext z
    change z.2 - P (diagForce f (solve (minusTwo A s t u v) f (fun i => (hf i).lip) hB hc (R z))) =
      z.2 - readPair u v f (solve (minusTwo A s t u v) f (fun i => (hf i).lip) hB hc (R z))
    rw [hEq]
  rw [hFE] at hF
  rw [hIE] at hI
  exact ⟨_,_,hF,hI⟩

#print axioms solve_price_of_margin
#print axioms blockEquiv_second_price

end
end ColdStartV13.VisitLocalChartSecondPrice
