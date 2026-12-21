import ColdStartV13.VisitCoefficientActualSlots
import ColdStartV13.VisitScheduledMarkTable
/-! Exact same z and Q slot tests in the manuscript's derivative table
and in the already validated spare-bank price. -/
namespace ColdStartV13.VisitCoefficientPricedTests
open Finset MeasureTheory Real InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientActualSlots ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitFullArraySpareDerivative ColdStartV13.VisitActualSpareInterval
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSlots
open private hsArray from ColdStartV13.ImplicitRowTestedSlots
open scoped Classical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

theorem Q_symmetric (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1) (y u v : X) :
    inner ℝ (Q μ β y u) v = inner ℝ (Q μ β y v) u := by
  rw [Q_test μ hb,Q_test μ hb]
  let T := fderiv ℝ (fderiv ℝ (ColdStartV13.RetainedWarmLikelihood.ell μ β)) y
  have hh := (ColdStartV13.RetainedWarmLikelihood.ell_contDiff μ hb)
  have htest (x w : X) :
      fderiv ℝ (fun a => fderiv ℝ (ColdStartV13.RetainedWarmLikelihood.ell μ β) a w) y x = T x w := by
    let ev := ContinuousLinearMap.apply ℝ ℝ w
    have hd := ev.hasFDerivAt.comp y ((hh.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt
    change fderiv ℝ (ev ∘ fderiv ℝ _) y x = _
    rw [hd.fderiv];rfl
  rw [htest,htest,hh.contDiffAt.isSymmSndFDerivAt (by norm_num) u v]

theorem tested_family {D I L : Type} [Fintype D] [Fintype I] [Fintype L]
    (M : (D→I)→I→I→ℝ) (H : (I→ℝ)→ℝ) (p t : ℝ) (hM : Bound M H p t)
    (i : Slots D) (w : L→I→ℝ) :
    (∑ j, hsNorm (testAt (matrixTensor M) i (w j))^2) ≤ t^2 * ∑ j, H (w j)^2 := by
  classical
  rw [mul_sum]
  apply sum_le_sum;intro j _
  have h := hM.2 i (w j)
  have h0 : 0≤hsNorm (testAt (matrixTensor M) i (w j)) := sqrt_nonneg _
  simpa only [mul_pow] using pow_le_pow_left₀ h0 h 2

theorem actual_all_slot_charge {D I : Type} [Fintype D] [Fintype I]
    (M : (D→I)→I→I→ℝ) (H : (I→ℝ)→ℝ) (c t : ℝ) (hM : Bound M H c t) (i : Slots D)
    (insert : X→(I→ℝ)) (μ : Measure X) [IsProbabilityMeasure μ] {β b p : ℝ}
    (hp : 10≤p) (hb₀ : 0<β) (hβ : β^2=p/(1+p)) (hb : b^2≤1/128) (A S : X) :
    let r := √(spareVariance (b^2) p)
    let ν := fixedRetainedPrior (retainedPrior μ b A) (b^2) (b • A)
    let y := spareRead b r β A S
    let U := fun v => hsNorm (testAt (matrixTensor M) i (insert v))^2
    U (z μ β y) + ∑ n : N, U (Q μ β y ((stdOrthonormalBasis ℝ X) n)) ≤
      t^2 * ∑ j : Option N, H (insert (slotVector ν (b^2) p S j))^2 := by
  intro r ν y U
  let w := fun j : Option N => insert (slotVector ν (b^2) p S j)
  have h := tested_family M H c t hM i w
  have hh := exact_price_vectors μ hp hb₀ hβ hb A S
  change (∑ j : Option N, U (slotVector ν (b^2) p S j)) ≤ _ at h
  calc
    U (z μ β y) + ∑ n : N, U (Q μ β y ((stdOrthonormalBasis ℝ X) n)) =
        U (slotVector ν (b^2) p S none) + ∑ n : N,U (slotVector ν (b^2) p S (some n)) := by
      congr 1
      · exact congrArg U hh.1.symm
      · exact sum_congr rfl (fun n _ => congrArg U (hh.2 n).symm)
    _ = ∑ j : Option N,U (slotVector ν (b^2) p S j) := (Fintype.sum_option (fun j : Option N => U (slotVector ν (b^2) p S j))).symm
    _ ≤ _ := h
end
end ColdStartV13.VisitCoefficientPricedTests
#print axioms ColdStartV13.VisitCoefficientPricedTests.Q_symmetric
#print axioms ColdStartV13.VisitCoefficientPricedTests.actual_all_slot_charge
