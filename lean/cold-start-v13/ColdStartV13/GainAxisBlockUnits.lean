import ColdStartV13.GainAxisTestedRestriction
import ColdStartV13.ImplicitRowPhysicalScale

/-! Physical vs. normalized axis units: each center-taking slot pays
one factor 1/r, whereas neither Gaussian inputs nor the output pay it. -/
open Finset
open scoped ContDiff
namespace ColdStartV13.GainAxisBlockUnits

noncomputable section
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.GainAxisTestedRestriction

universe u
variable {B ι : Type u} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- Coordinate scaling on each input block, without scaling the output. -/
def blockScale (q : B→ℝ) : V (B×ι)→L[ℝ]V (B×ι) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : B×ι=>ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : B×ι=>q i.1 • PiLp.proj (𝕜:=ℝ) 2 (fun _ : B×ι=>ℝ) i))

omit [DecidableEq B] [DecidableEq ι] in
@[simp] theorem blockScale_apply (q : B→ℝ) (z : V (B×ι)) (i : B×ι) :
    blockScale q z i=q i.1*z i := rfl

theorem blockScale_basis (q : B→ℝ) (i : B×ι) :
    blockScale q (basisDir i)=q i.1 • basisDir i := by
  apply PiLp.ext
  intro j
  by_cases h : j=i
  · subst j; rfl
  · simp [blockScale_apply,basisDir,EuclideanSpace.single,h]

/-- True tested tensor derivative under independent input-block units.
A restriction fixes the block separately in each input and output
slot, so the price is the product over input slots only. -/
theorem restrict_blockScaled_deriv (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) :
    restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b =
      fun v=>(∏ j : Fin n,q (b (.inr j)))*
        restrictSlots (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z))) b v := by
  funext v
  rw [(blockScale q).iteratedFDeriv_comp_right hf z le_rfl]
  unfold restrictSlots coeffTensor
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,blockScale_basis]
  rw [ContinuousMultilinearMap.map_smul_univ]
  rfl

theorem tested_blockScaled_deriv (f : V (B×ι)→V (B×ι)) {n : ℕ}
    (hf : ContDiff ℝ n f) (q : B→ℝ) (hq : ∀ j,0≤q j) (z : V (B×ι))
    (b : PUnit.{1}⊕Fin n→B) {c : ℝ}
    (h : allTests (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z)))
      (fun _ w => Real.sqrt (energy w)) c) :
    allTests (restrictSlots (coeffTensor (iteratedFDeriv ℝ n (f ∘ blockScale q) z)) b)
      (fun _ w=>Real.sqrt (energy w)) ((∏ j : Fin n,q (b (.inr j)))*c) := by
  rw [restrict_blockScaled_deriv f hf q z b]
  let D := restrictSlots (coeffTensor (iteratedFDeriv ℝ n f (blockScale q z))) b
  let p := ∏ j : Fin n, q (b (.inr j))
  have hp : 0≤p := prod_nonneg (fun j _=>hq (b (.inr j)))
  have hD := allTests_restrictSlots _ b h
  have eq : (fun v=>p*D v) = linearCombination (fun _ : PUnit.{1}=>p) (fun _=>D) := by
    funext v
    simp [linearCombination]
  change allTests (fun v=>p*D v) _ (p*c)
  rw [eq]
  intro i w
  simpa [abs_of_nonneg hp,mul_assoc] using
    allTests_linearCombination (fun _ : PUnit.{1}=>p) (fun _=>D)
      (fun _ _ v=>Real.sqrt (energy v)) (fun _=>c) (fun _=>hD) i w

variable {d : Type} [Fintype d]

/-- The actual anisotropic normalized-to-physical change: center
slots receive r⁻¹; horizontal Gaussian slots are unchanged. -/
def axisUnits (r : ℝ) : V (Option Unit×d)→L[ℝ]V (Option Unit×d) :=
  blockScale (fun b => if b=none then r⁻¹ else 1)

theorem axisUnits_center {r : ℝ} (hr : 0<r) (y : V (Option Unit×d)) :
    r • projectBlock none (axisUnits r y)=projectBlock none y := by
  apply PiLp.ext
  intro i
  change r * (axisUnits r y (none,i))=y (none,i)
  rw [axisUnits,blockScale_apply,ite_eq_left rfl,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem axisUnits_normal (r : ℝ) (y : V (Option Unit×d)) :
    projectBlock (some ()) (axisUnits r y)=projectBlock (some ()) y := by
  apply PiLp.ext
  intro i
  change (axisUnits r y (some (),i))=y (some (),i)
  rw [axisUnits,blockScale_apply,ite_eq_right (Option.some_ne_none ()),one_mul]

end
end ColdStartV13.GainAxisBlockUnits
