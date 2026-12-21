import ColdStartV13.ImplicitRowBlockHessian
import ColdStartV13.ImplicitRowFinitePrimitive

/-!
# Exact finite normalized physical multiblock row bound

This assembles the ambient primitive theorem with the actual
physical multiblock equations. Each affine read is a scalar block
map. Its normalized one-slot cap and both local Hessian comparators
follow from the physical coefficient and weighted Gram hypotheses.
The conclusion is on the true heterogeneous displacement tensor
with equivalent ambient padding, not on a generic assumed row jet.
-/

namespace ColdStartV13.ImplicitRowNormalizedBlocks

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.ImplicitRowAffinePush
open ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u
variable {B ι : Type u} {J M : Type*} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype M]

omit [DecidableEq ι] in
private theorem constant_multiTest {S : Type*} [Fintype S] (T : Tensor S ι)
    (i : S) (w : ι→ℝ) :
    multiTest (D:=fun _ : S=>ι) T i w = testAt T i w := by
  funext z
  unfold multiTest testAt
  apply sum_congr rfl
  intro k _
  apply congrArg (w k * ·)
  apply congrArg T
  funext s
  by_cases h : s=i
  · subst s; simp [multiInsert]
  · simp [multiInsert,h]

set_option maxHeartbeats 800000 in
/-- Primitive split and tested force budgets transport exactly
through the genuine analytic common-ambient lift. -/
theorem liftForce_controls (b : B) (f : V ι→V ι) (hf : ContDiff ℝ ω f)
    (x : V (B×ι)) (n : ℕ) {c : ℝ} (hc : 0≤c)
    (G : (PUnit.{1}⊕Fin n)→(ι→ℝ)→ℝ)
    (hs : allSplits (coeffTensor (jet f (projectBlock b x) n)) c)
    (ht : allTests (coeffTensor (jet f (projectBlock b x) n)) G c) :
    allSplits (coeffTensor (jet (liftForce b f) x n)) c ∧
      allTests (coeffTensor (jet (liftForce b f) x n))
        (fun s w=>G s (w∘blockEmbedding b)) c := by
  rw [lifted_force_coeffTensor b f hf x n]
  constructor
  · apply (allSplits_padTensor_iff _ _ hc).mpr
    intro p hp hn
    have hh := hs p hp hn
    unfold ColdStartV13.ImplicitRowTensorSlots.splitFor at hh
    have he : multiFlatten (D:=fun _ : PUnit.{1}⊕Fin n=>ι) (coeffTensor (jet f (projectBlock b x) n)) p =
        flatten (coeffTensor (jet f (projectBlock b x) n)) p := rfl
    rw [he]
    convert hh using 1
  · intro s w
    rw [hsNorm_testAt_padTensor,constant_multiTest]
    have hh := ht s (w∘blockEmbedding b)
    simp only [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm] at hh
    convert hh using 1
    congr 3 <;> apply Subsingleton.elim


omit [DecidableEq ι] in
/-- Normalized affine inclusion is the exact linear composed read
plus a constant offset. -/
theorem lifted_affineRead_eq (b : B) (a : B→ℝ) (z : V ι) :
    (includeBlock b ∘ affineRead a z) =
      fun v=>(includeBlock b).comp (scalarRead a) v+includeBlock b z := by
  funext v
  simp [affineRead]

/-- In a first-order affine term, the exact Fréchet coefficient's
ordinary split budget is one. -/
theorem lifted_affineRead_first_budget (b : B) (a : B→ℝ) (z : V ι)
    (ha : energy a≤1) (x : V (B×ι)) :
    allSplits (coeffTensor (jet (includeBlock b ∘ affineRead a z) x 1)) 1 := by
  let L : V (B×ι)→L[ℝ] V (B×ι) := (includeBlock b).comp (scalarRead a)
  have hE : jet (includeBlock b ∘ affineRead a z) x 1 =
      (continuousMultilinearCurryFin1 ℝ (V (B×ι)) (V (B×ι))).symm L := by
    ext1 v
    rw [lifted_affineRead_eq]
    exact affine_jet_one_apply L _ _ _
  rw [hE]
  intro p hp hn u v
  exact (first_coeff_allSplits L p hp hn u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lifted_scalarRead_norm_le (ι:=ι) b a ha) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

set_option maxHeartbeats 900000 in
/-- Full finite normalized physical multiblock row bound, starting
from the primitive spatial force jet estimates, true scalar block
coefficients, and exact weighted spatial Gram comparison. -/
theorem finite_normalized_physical_rows
    (b : B) (A : J→J→ℝ) (f : J→V ι→V ι) (Y : V (B×ι)→J→V ι)
    (η : J→B→ℝ) (z : J→V ι)
    (hY : ContDiff ℝ ω Y) (hf : ∀ j,ContDiff ℝ ω (f j))
    (h : ∀ x i,Y x i-affineRead (η i) (z i) x=∑ j,A i j • f j (Y x j))
    (x : V (B×ι)) {a L : ℝ} (ha : 0≤a) (hL : 0≤L) (hsmall : a*L≤1/8)
    (hrow : ∀ i,∑ j,|A i j|≤L) (hη : ∀ j,energy (η j)≤1)
    (U : J→V ι→L[ℝ] V M) (H : (ι→ℝ)→ℝ)
    (hH : ∀ w,0≤H w)
    (hGram : ∀ i w,∑ j, |A i j| * gramEnergy (U j) w ≤ L*H w)
    {m : ℝ} (hm : 0<m)
    (hCoerc : ∀ w : B×ι→ℝ,m*Real.sqrt (energy w) ≤ Real.sqrt (blockReference H w))
    (hForce : ∀ j n,0<n →
      allSplits (coeffTensor (jet (f j) (Y x j) n)) (a*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet (f j) (Y x j) n)) (fun _ w=>Real.sqrt (gramEnergy (U j) w)) (a*(2:ℝ)^n))
    {n : ℕ} (hn : 0<n) :
    (a*L)*(8:ℝ)^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding b n) (mixedCoeff (jet (fun w=>Y w i-affineRead (η i) (z i) w) x n)))
      (fun _ w=>Real.sqrt (blockReference H w)) := by
  let d := fun w j=>affineRead (η j) (z j) w
  let YA := liftRows b Y
  let dA := liftRows b d
  let fA := fun j=>liftForce b (f j)
  let Q j w := gramEnergy (U j) (w∘blockEmbedding b)
  let H0 : (B×ι→ℝ)→ℝ := blockReference H
  have hd0 : ContDiff ℝ ω d := by
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ω (fun v=>scalarRead (ι:=ι) (η j) v+z j)
    exact (scalarRead (ι:=ι) (η j)).contDiff.add contDiff_const
  have hYA : ContDiff ℝ ω YA := liftRows_contDiff b Y hY
  have hdA : ContDiff ℝ ω dA := liftRows_contDiff b d hd0
  have hfA : ∀ j,ContDiff ℝ ω (fA j) := fun j=>liftForce_contDiff b (f j) (hf j)
  have hEq : ∀ w i,YA w i-dA w i=∑ j,A i j • fA j (YA w j) :=
    lift_row_equation b A f Y d h
  have hQ (j : J) (w : B×ι→ℝ) : 0≤Q j w := energy_nonneg _
  have hH0 : ∀ w,0≤H0 w := blockReference_nonneg H hH
  have hFphys (j : J) (r : ℕ) (hr : 0<r) :
      allSplits (coeffTensor (fJet fA YA x j r)) (a*(2:ℝ)^r) ∧
      allTests (coeffTensor (fJet fA YA x j r)) (fun _ w=>Real.sqrt (Q j w)) (a*(2:ℝ)^r) := by
    have hh := hForce j r hr
    have hProj : projectBlock b (YA x j)=Y x j := project_includeBlock b _
    exact liftForce_controls b (f j) (hf j) (YA x j) r (by positivity)
      (fun _ w=>Real.sqrt (gramEnergy (U j) w))
      (by rw [hProj]; exact hh.1) (by rw [hProj]; exact hh.2)
  have hAfirst (j : J) : allSplits (coeffTensor (dJet dA x j 1)) 1 :=
    lifted_affineRead_first_budget b (η j) (z j) (hη j) x
  have hAzero (j : J) (r : ℕ) (hr : 1<r) : dJet dA x j r=0 := by
    change jet (includeBlock b ∘ affineRead (η j) (z j)) x r=0
    rw [lifted_affineRead_eq]
    exact affine_jet_higher_zero _ _ x r hr
  have hRoot : ∀ i w,∑ j, |A i j| * Q j w ≤ L*H0 w := root_block_budget b A hL U H hH hGram
  have hPush {r : ℕ} (γ : Composition r) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s)≃PUnit.{1}) (i : J) (w : B×ι→ℝ) :
      ∑ j, |A i j| * Q j (affinePush e (childCoeff γ.blocks
        (fun k=>dJet dA x j (γ.blocks.get k)) s) w) ≤ L*H0 w :=
    actual_affine_child_budget b A η hη z x U H hGram γ.blocks s e i w
  have hA := actual_finite_primitive_row_bound A fA YA dA hYA hdA hfA hEq x ha hL hsmall hrow
    Q H0 hQ hH0 hm hCoerc hFphys hAfirst hAzero hRoot hPush hn
  have hh (i : J) :
      rowTensor YA dA x n i =
      padTensor (rowEmbedding b n) (mixedCoeff (jet (fun w=>Y w i-affineRead (η i) (z i) w) x n)) := by
    unfold rowTensor
    have hD : (fun w=>YA w i-dA w i) = includeBlock b ∘ fun w=>Y w i-affineRead (η i) (z i) w := by
      funext w
      simp [YA,dA,d,liftRows,map_sub,Function.comp_apply]
    rw [hD]
    exact lifted_output_coeffTensor b _
      ((contDiff_pi.mp hY i).sub (contDiff_pi.mp hd0 i)) x n
  rw [funext hh] at hA
  exact hA

end
end ColdStartV13.ImplicitRowNormalizedBlocks
