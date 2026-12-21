import ColdStartV13.VisitGaussianV0704Step92DecoderTestTelescope

/-! Finite-depth kernel substitution. The local comparison is checked
uniformly at each possible current center, so no measurable selection of
optimal couplings is part of the multi-step statement. -/
namespace ColdStartV13.V0704PathTelescope
open MeasureTheory ProbabilityTheory
open VisitGaussianV0704Step92DecoderTestTelescope (TestClose advance)
open scoped NNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem uniform {P Q : ℕ→Measure E}
    (hP : ∀ n,IsProbabilityMeasure (P n)) (hQ : ∀ n,IsProbabilityMeasure (Q n))
    {F K : ℕ→Kernel E E} (hF : ∀ n,IsMarkovKernel (F n)) (hK : ∀ n,IsMarkovKernel (K n))
    {e : ℝ} {N : ℕ}
    (p : ∀ {j : ℕ},j<N → P (j+1)=F j ∘ₘ P j)
    (q : ∀ {j : ℕ},j<N → Q (j+1)=K j ∘ₘ Q j)
    (h0 : TestClose (P 0) (Q 0) e)
    (localError : ∀ {j : ℕ}, j<N → ∀ x,TestClose (F j x) (K j x) e)
    (contract : ∀ {j : ℕ}, j<N → ∀ (f : E→ᵇℝ) {L : ℝ≥0},0<L→LipschitzWith L f→
      LipschitzWith L (fun x=>∫ y,f y ∂K j x)) :
    TestClose (P N) (Q N) (((N:ℝ)+1)*e) := by
  have h (j : ℕ) (hj : j≤N) : TestClose (P j) (Q j) (((j:ℝ)+1)*e) := by
    induction j with
    | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using h0
    | succ j ih =>
      have hj' : j<N := by omega
      let := hP j
      let := hQ j
      let := hF j
      let := hK j
      rw [p hj',q hj']
      have h := advance (P j) (Q j) (F j) (K j) (ih hj'.le) (localError hj') (contract hj')
      convert h using 1
      push_cast
      ring
  exact h N le_rfl

end
end ColdStartV13.V0704PathTelescope
#print axioms ColdStartV13.V0704PathTelescope.uniform
