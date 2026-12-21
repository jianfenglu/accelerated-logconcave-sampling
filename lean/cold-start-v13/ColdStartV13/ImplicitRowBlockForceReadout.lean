import ColdStartV13.ImplicitRowForceReadout
import ColdStartV13.ImplicitRowKernelBlocks

/-!
# Normalized true force readout on all input blocks

The selected output is only zero-padded. The genuine affine
center and Gaussian input coordinates are not restricted.
-/
namespace ColdStartV13.ImplicitRowBlockForceReadout

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowNormalizedBlocks ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowForceReadout
open ColdStartV13.ImplicitRowAffinePush ColdStartV13.ImplicitRowAffineStars
open ColdStartV13.ImplicitRowUniformIntegral
open scoped ContDiff

noncomputable section

universe u
variable {B ι : Type u} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
  {J : Type*}

set_option maxHeartbeats 900000 in
theorem block_force_readout (out : B) (f : J→V ι→V ι)
    (Y : V (B×ι)→J→V ι) (hY : ∀ j,ContDiff ℝ ω (fun y=>Y y j))
    (hf : ∀ j,ContDiff ℝ ω (f j)) (η : J→B→ℝ) (z : J→V ι)
    (hη : ∀ j,energy (η j)≤1) (x : V (B×ι))
    {a α : ℝ} (ha : 0≤a) (hα : 0≤α) (hα' : α≤1/8)
    (hForce : ∀ j k,0<k → allSplits (coeffTensor (jet (f j) (Y x j) k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (jet (f j) (Y x j) k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    (hbud : ∀ k,0<k → α*(8:ℝ)^k ∈ budgetSet
      (rowTensor (fun y j=>includeBlock out (Y y j))
        (fun y j=>includeBlock out (affineRead (η j) (z j) y)) x k)
      (fun _ w=>Real.sqrt (energy w)))
    {n : ℕ} (hn : 0<n) :
    a*(16:ℝ)^n ∈ budgetSet
      (rowTensor (fun y j=>includeBlock out (f j (Y y j))) (fun _ _=>0) x n)
      (fun _ w=>Real.sqrt (energy w)) := by
  let Y' := fun y j=>includeBlock out (Y y j)
  let d' := fun y j=>includeBlock out (affineRead (η j) (z j) y)
  let f' := fun j=>liftForce out (f j)
  let D := fun j=>(includeBlock (ι:=ι) out).comp (scalarRead (ι:=ι) (η j))
  have hA (j : J) : (fun y=>d' y j)=fun y=>D j y+includeBlock out (z j) := by
    funext y
    exact congrFun (lifted_affineRead_eq out (η j) (z j)) y
  have hV (j : J) : ContDiff ℝ ω (fun y=>Y' y j) :=
    (includeBlock (ι:=ι) out).contDiff.comp (hY j)
  have hd' (j : J) : ContDiff ℝ ω (fun y=>d' y j) := by
    rw [hA]
    exact (D j).contDiff.add contDiff_const
  have hf' (j : J) : ContDiff ℝ ω (f' j) := liftForce_contDiff out (f j) (hf j)
  have hD (j : J) : ‖D j‖≤1 := lifted_scalarRead_norm_le out (η j) (hη j)
  have hF' (j : J) (k : ℕ) (hk : 0<k) :
      allSplits (coeffTensor (fJet f' Y' x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f' Y' x j k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k) := by
    have he : projectBlock out (Y' x j)=Y x j := project_includeBlock out _
    have H := hForce j k hk
    exact liftForce_euclidean_controls out (f j) (hf j) (Y' x j) k (by positivity)
      (by rw [he]; exact H.1) (by rw [he]; exact H.2)
  refine ⟨by positivity,fun j=>?_⟩
  have hhA : d' = (fun y q=>D q y+includeBlock out (z q)) := by
    funext y q
    exact congrFun (hA q) y
  have h := true_force_readout_euclidean f' Y' d' hV hd' hf' x ha hα hα' hF'
    (by rw [hhA]; exact affine_row_split D (fun q=>includeBlock out (z q)) hD x)
    (fun q k hk=>by unfold dJet; rw [hA]; exact affine_jet_higher_zero _ _ x k hk)
    (by rw [hhA]; exact affine_row_push_energy D (fun q=>includeBlock out (z q)) hD x)
    hbud hn j
  · have he : (fun y=>f' j (Y' y j))=fun y=>includeBlock out (f j (Y y j)) := by
      funext y
      simp [f',Y',liftForce,project_includeBlock]
    rw [he] at h
    simpa only [rowTensor,sub_zero] using h

end
end ColdStartV13.ImplicitRowBlockForceReadout
