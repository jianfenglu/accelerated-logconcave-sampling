import ColdStartV13.VisitLocalAugmentedClockRows
import ColdStartV13.ClockFittedAllSlots

/-! Native Jacobian banks of the actual two fitted clock corrections.
The centre is stored in the common block coordinates, so its scaling
is retained, and no Hessian test is imposed on the affine identity. -/
namespace ColdStartV13.ClockActualFittedWeightedBanks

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
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} {q L r : ℝ}

/-- Exact fitted correction (Θ−A) in the two physical Gaussian output
blocks, with a zero centre output. -/
def fittedCorrection (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (z : Joint ι) : Joint ι :=
  let A := WithLp.toLp 2 (projectBlock (some false) z,projectBlock (some true) z)
  let X := x+r • projectBlock none z
  let Θ := localClock terminal F hr hr1 X u A
  includeBlock (some false) (Θ.fst-A.fst)+includeBlock (some true) (Θ.snd-A.snd)

private theorem rawBank_fderiv {I : Type} [Fintype I] [DecidableEq I]
    (P : V I→V I) (x : V I) (n : ℕ) :
    ColdStartV13.ClockFittedAllSlots.rawBank (fderiv ℝ P) x n =
      endpointTensor (coeffTensor (iteratedFDeriv ℝ (n+1) P x)) := by
  funext w i j
  unfold ColdStartV13.ClockFittedAllSlots.rawBank ColdStartV13.ClockFittedAllSlots.entry
  unfold endpointTensor coeffTensor
  change (iteratedFDeriv ℝ n (fderiv ℝ P) x (fun k=>basisDir (w k)) (basisDir j)) i =
    (iteratedFDeriv ℝ (n+1) P x (fun k=>basisDir (Fin.snoc (α:=fun _=>I) w j k))) i
  have he : Fin.init (fun k=>basisDir (Fin.snoc (α:=fun _=>I) w j k)) =
      (fun k=>basisDir (w k)) := by funext k; simp [Fin.init]
  rw [iteratedFDeriv_succ_apply_right,he]
  simp

private theorem coefficient_add {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} (P Q : V I→V I) (x : V I)
    (hP : ContDiff ℝ n P) (hQ : ContDiff ℝ n Q) :
    coeffTensor (iteratedFDeriv ℝ n (fun y=>P y+Q y) x) =
      fun z=>coeffTensor (iteratedFDeriv ℝ n P x) z+coeffTensor (iteratedFDeriv ℝ n Q x) z := by
  change coeffTensor (iteratedFDeriv ℝ n (P+Q) x) = _
  have h := iteratedFDeriv_add_apply (x:=x) hP.contDiffAt hQ.contDiffAt
  rw [h]
  rfl

set_option maxHeartbeats 1600000 in
/-- Literal D^n of the A-Jacobian of both original fitted chart corrections,
for arbitrary n and every tested slot. The native Jac argument is the exact
continuous fit at the same physical point as the comparison Hessians. -/
theorem actual_fitted_correction_banks {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) (n : ℕ) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    let C := a*rowBound p q*(16*r)^(n+1)*s₀/s₀^(n+1)
    let c := (Nat.factorial (n+1):ℝ)*C
    let P := fittedCorrection terminal F hr hr1 x u
    ContDiff ℝ ω P ∧ Bound (ColdStartV13.ClockFittedAllSlots.rawBank (fderiv ℝ P) Z n)
      (fun w=>Real.sqrt (blockReference (fun v=>H v/a) w)) (c+c) (c+c) := by
  intro p a q L F μ R Y H s₀ C c P
  obtain ⟨hY,h0⟩ := scheduled_augmented_clock_row_jets_with_smooth hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode terminal x hu Z (some false) (n:=n+1) (by omega)
  have h1 := (scheduled_augmented_clock_row_jets_with_smooth hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode terminal x hu Z (some true) (n:=n+1) (by omega)).2
  let row (b : Bool) := fun v : Joint (Fin d)=>Y v (.inr b)
  let field (b : Bool) := includeBlock (some b) ∘ row b
  let Wt := fun w : Option Bool×Fin d→ℝ=>Real.sqrt (blockReference (fun v=>H v/a) w)
  have hRow (b : Bool) : ContDiff ℝ ω (row b) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ClockRows p=>V (Fin d)) (.inr b)).contDiff.comp hY
  have hField (b : Bool) : ContDiff ℝ ω (field b) := (includeBlock (some b)).contDiff.comp (hRow b)
  have hP : P=fun v=>field false v+field true v := by
    funext v
    have h := actual_augmented_clock_readouts terminal F hr hr1 x u v
    unfold P fittedCorrection
    change includeBlock (some false) _ + includeBlock (some true) _ =
      includeBlock (some false) (Y v (.inr false)) + includeBlock (some true) (Y v (.inr true))
    exact congrArg₂ (fun a b=>includeBlock (some false) a+includeBlock (some true) b)
      h.1.symm h.2.symm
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

end
end ColdStartV13.ClockActualFittedWeightedBanks
#print axioms ColdStartV13.ClockActualFittedWeightedBanks.actual_fitted_correction_banks
