import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.ClockActualFittedWeightedBanks
import ColdStartV13.VisitScheduledPhysicalScore
import ColdStartV13.ClockFittedAllSlots

/-! Native Jacobian banks of the actual two fitted clock corrections.
The centre is stored in the common block coordinates, so its scaling
is retained, and no Hessian test is imposed on the affine identity. -/
namespace ColdStartV13.VisitStackAuxiliaryWeightedN

open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitInverseScoreBanks (E₀)
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.ClockFittedAllSlots
open ColdStartV13.VisitFreshLiteralPair
open private rawBank_fderiv coefficient_add from ColdStartV13.ClockActualFittedWeightedBanks
open private bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} {q L r : ℝ}

def fittedRows (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (weights : Bool→Cube p→ℝ) (z : VisitLocalAugmentedReadoutJets.Joint ι) : VisitLocalAugmentedReadoutJets.Joint ι :=
  let Y := physicalReadRows F hr hr1 x weights
  includeBlock (some false) (Y z (.inr false))+includeBlock (some true) (Y z (.inr true))

theorem fit_eq {d : ℕ} (F : Frame p q L (V (Fin d))) (hr : 0<r) (hr1 : r≤1)
    (x : V (Fin d)) (u : Times) (z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) :
    fittedRows F hr hr1 x (pairWeights p r q L u) z =
      let k := correction F hr hr1 u (x+r • projectBlock none z)
        (projectBlock (some false) z,projectBlock (some true) z)
      includeBlock (some false) k.1+includeBlock (some true) k.2 := rfl

set_option maxHeartbeats 1600000 in
/-- Literal D^n of the A-Jacobian of both original fitted chart corrections,
for arbitrary n and every tested slot. The native Jac argument is the exact
continuous fit at the same physical point as the comparison Hessians. -/
theorem arbitrary_fitted_correction_banks {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) (weights : Bool→Cube (s*B)→ℝ)
    (hweights : ∀b,∑j,|weights b j|≤rowBound (s*B) (Precision.q B K))
    (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) (n : ℕ) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalReadRows F hr hr1 x weights
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    let C := a*rowBound p q*(16*r)^(n+1)*s₀/s₀^(n+1)
    let c := (Nat.factorial (n+1):ℝ)*C
    let P := fittedRows F hr hr1 x weights
    ContDiff ℝ ω P ∧ Bound (ColdStartV13.ClockFittedAllSlots.rawBank (fderiv ℝ P) Z n)
      (fun w=>Real.sqrt (blockReference (fun v=>H v/a) w)) (c+c) (c+c) := by
  intro p a q L F μ R Y H s₀ C c P
  obtain ⟨hY,h0⟩ := scheduled_arbitrary_read_rows_jets hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode x weights hweights Z (some false) (n:=n+1) (by omega)
  have h1 := (scheduled_arbitrary_read_rows_jets hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode x weights hweights Z (some true) (n:=n+1) (by omega)).2
  let row (b : Bool) := fun v : VisitLocalAugmentedReadoutJets.Joint (Fin d)=>Y v (.inr b)
  let field (b : Bool) := includeBlock (some b) ∘ row b
  let Wt := fun w : Option Bool×Fin d→ℝ=>Real.sqrt (blockReference (fun v=>H v/a) w)
  have hRow (b : Bool) : ContDiff ℝ ω (row b) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : VisitLocalAugmentedReadoutJets.ClockRows p=>V (Fin d)) (.inr b)).contDiff.comp hY
  have hField (b : Bool) : ContDiff ℝ ω (field b) := (includeBlock (some b)).contDiff.comp (hRow b)
  have hP : P=fun v=>field false v+field true v := rfl
  have hBudget (b : Bool) :
      allSplits (coeffTensor (iteratedFDeriv ℝ (n+1) (field b) Z)) c ∧
      allTests (coeffTensor (iteratedFDeriv ℝ (n+1) (field b) Z)) (fun _ w=>Wt w) c := by
    have haff : affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b))=0 := by
      funext v
      simp [affineRead,affineBlocks,affineOffset,scalarRead]
    have hh :
        allSplits (coeffTensor (jet (field b) Z (n+1))) C ∧
        allTests (coeffTensor (jet (field b) Z (n+1))) (fun _ w=>Wt w) C := by
      rw [show field b = includeBlock (some b) ∘ row b from rfl,
        lifted_output_coeffTensor (some b) (row b) (hRow b)]
      have hSrc : C ∈ budgetSet
          (fun i=>ColdStartV13.ImplicitRowTensorPadding.padTensor (rowEmbedding (some b) (n+1))
            (mixedCoeff (jet (fun v=>Y v i-affineRead (affineBlocks p q L r i)
              (affineOffset (p:=p) x i) v) Z (n+1)))) (fun _ w=>Wt w) := by
        cases b
        · exact h0
        · exact h1
      have hrb := hSrc.2 (.inr b)
      dsimp only at hrb
      rw [haff] at hrb
      simpa only [Pi.zero_apply,sub_zero,row] using hrb
    have hraw : iteratedFDeriv ℝ (n+1) (field b) Z =
        ((n+1).factorial:ℝ) • jet (field b) Z (n+1) := by
      rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ) ≠ 0),one_smul]
    rw [hraw,coeffTensor_smul]
    exact scaled_controls hh.1 hh.2 (by positivity)
  have hSum :
      allSplits (coeffTensor (iteratedFDeriv ℝ (n+1) P Z)) (c+c) ∧
      allTests (coeffTensor (iteratedFDeriv ℝ (n+1) P Z)) (fun _ w=>Wt w) (c+c) := by
    rw [hP,coefficient_add _ _ _ ((hField false).of_le (by simp)) ((hField true).of_le (by simp))]
    let T := fun b : Bool=>coeffTensor (iteratedFDeriv ℝ (n+1) (field b) Z)
    have he : (fun w=>T false w+T true w) = linearCombination (fun _ : Bool=>1) T := by
      funext w
      simp [linearCombination,add_comm]
    change allSplits (fun w=>T false w+T true w) _ ∧ allTests (fun w=>T false w+T true w) _ _
    rw [he]
    refine ⟨?_,?_⟩
    · simpa [Fintype.sum_bool,T,two_mul] using allSplits_linearCombination (fun _ : Bool=>1)
        (fun _=>c) T (fun b=>(hBudget b).1)
    · intro i w
      simpa [Fintype.sum_bool,T,two_mul,add_mul] using allTests_linearCombination (fun _ : Bool=>1) T
        (fun _ _ w=>Wt w) (fun _=>c) (fun b=>(hBudget b).2) i w
  refine ⟨?_,?_⟩
  · rw [hP]
    exact (hField false).add (hField true)
  · rw [rawBank_fderiv]
    exact bound_endpointTensor _ _ hSum.1 hSum.2

set_option maxHeartbeats 1600000 in
/-- Actual inverse-score blocks at an arbitrary original auxiliary
readout. The complete same-state Hessian bank and inverse are not
replaced by those of an endpoint or by an unweighted operator norm. -/
theorem physical_score {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) (u : Times) (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let weights := pairWeights p r q L u
    let Y := physicalReadRows F hr hr1 x weights
    let H := fun (z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedRows F hr hr1 x weights
    let N := physicalN none r P
    let c := 12*priceC q*a
    (∃ e : VisitLocalAugmentedReadoutJets.Joint (Fin d)≃ₜVisitLocalAugmentedReadoutJets.Joint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN none r base P=N) ∧
    (∀ y,(Q none).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q L F μ R weights Y H Wt P N c
  have hI := scheduled_row_inputs hB hK hdy hCut
  have hq := hI.2.1
  have hq2 := hI.2.2.1
  have ha : 0<a := Precision.a_pos (by omega)
  have hw := pair_weights_le hr hr1 F.q_pos F.q_ceil F.L_floor hI.2.2.2.2.1 hI.2.2.2.2.2.1 u
  have ht (z n) := arbitrary_fitted_correction_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode x
    weights hw z n
  have hzero (y) : Q none (P y)=0 := by
    ext i
    rcases i with ⟨k,i⟩
    cases k <;> simp [Q_apply,P,fittedRows]
  apply actual_physical_from_uniform P none hzero (ht Z 0).1 Wt (fun _ _=>Real.sqrt_nonneg _) hq ha hr
    (priceC_small hq hq2 hB hr hr1) _ Z
  intro z n hn
  exact bound_grow (fun _=>Real.sqrt_nonneg _) (ht z n).2
    (local_raw_cap hB hK hdy hCut hr hr1 hn) (local_raw_cap hB hK hdy hCut hr hr1 hn)

end
end ColdStartV13.VisitStackAuxiliaryWeightedN
#print axioms ColdStartV13.VisitStackAuxiliaryWeightedN.fit_eq
#print axioms ColdStartV13.VisitStackAuxiliaryWeightedN.arbitrary_fitted_correction_banks
#print axioms ColdStartV13.VisitStackAuxiliaryWeightedN.physical_score
