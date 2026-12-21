import ColdStartV13.ImplicitRowTensorPadding
import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Exact analytic lift of finite physical block rows

The physical input is a finite tuple of spatial blocks. Embed each
spatial output into one fixed ambient block, and let the force read
that block only. This is a conjugacy of the actual finite equations,
with zero-padding of their derivative tensors (not a dimension bound).
-/

namespace ColdStartV13.ImplicitRowBlockLift

open Finset ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor
open private ColdStartV13.ImplicitRowTensorSlots.splitFor from ColdStartV13.ImplicitRowTensorSlots
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ForceCumulantPullback.zeroExtension from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.zeroExtension_on_range from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ForceCumulantPullback.zeroExtension_off_range from ColdStartV13.ForceCumulantPullback
open scoped ContDiff

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u
variable {B ι : Type u} {J : Type*} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- One-block coordinate inclusion into the physical input space. -/
def blockEmbedding (b : B) : ι ↪ B×ι where
  toFun i := (b,i)
  inj' := fun _ _ h=>congrArg Prod.snd h

omit [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] in
@[simp] theorem blockEmbedding_apply (b : B) (i : ι) : blockEmbedding b i = (b,i) := rfl

/-- Orthogonal projection onto one spatial block. -/
def projectBlock (b : B) : V (B×ι)→L[ℝ] V ι :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι=>ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i => PiLp.proj (𝕜:=ℝ) 2 (fun _ : B×ι=>ℝ) (b,i)))

/-- Orthogonal zero inclusion of a spatial block. -/
def includeBlock (b : B) : V ι→L[ℝ] V (B×ι) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : B×ι=>ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : B×ι => if i.1=b then
      PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i.2 else 0))

omit [DecidableEq B] [DecidableEq ι] in
@[simp] theorem projectBlock_apply (b : B) (z : V (B×ι)) (i : ι) :
    projectBlock b z i=z (b,i) := rfl

omit [DecidableEq ι] in
@[simp] theorem includeBlock_apply (b : B) (z : V ι) (i : B×ι) :
    includeBlock b z i=if i.1=b then z i.2 else 0 := by
  change (if i.1=b then PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i.2 else 0) z = _
  split <;> rfl

omit [DecidableEq ι] in
@[simp] theorem project_includeBlock (b : B) (z : V ι) : projectBlock b (includeBlock b z)=z := by
  apply PiLp.ext
  intro i
  simp

/-- A coordinate outside the selected block projects to zero.
This is what makes the ambient force jet a true zero extension. -/
theorem projectBlock_basis (b : B) (i : B×ι) :
    projectBlock b (basisDir i)=if i.1=b then basisDir i.2 else 0 := by
  apply PiLp.ext
  intro j
  obtain ⟨q,k⟩ := i
  by_cases h : q=b
  · subst q
    simp [basisDir, EuclideanSpace.single,Prod.ext_iff]
  · simp [basisDir, EuclideanSpace.single,Prod.ext_iff,h,Ne.symm h]

/-- Analytic force or observation lifted into one output block, while
the map itself reads only the same spatial block. -/
def liftForce (b : B) (f : V ι→V ι) : V (B×ι)→V (B×ι) :=
  includeBlock b ∘ f ∘ projectBlock b

/-- A row dependent on all physical input blocks, with output padded
in one selected spatial block. -/
def liftRows (b : B) (Y : V (B×ι)→J→V ι) (x : V (B×ι)) (i : J) : V (B×ι) :=
  includeBlock b (Y x i)

omit [DecidableEq ι] in
/-- The entire lifted equation is exact, for arbitrary signed weights
and without assuming uniqueness at this point. -/
theorem lift_row_equation [Fintype J] (b : B) (A : J→J→ℝ) (f : J→V ι→V ι)
    (Y d : V (B×ι)→J→V ι)
    (h : ∀ x i, Y x i-d x i = ∑ j,A i j • f j (Y x j)) :
    ∀ x i,liftRows b Y x i-liftRows b d x i =
      ∑ j,A i j • liftForce b (f j) (liftRows b Y x j) := by
  intro x i
  simp only [liftRows,liftForce,Function.comp_apply,project_includeBlock,← map_sub,h,map_sum,map_smul]

omit [DecidableEq ι] in
theorem liftRows_contDiff [Fintype J] (b : B) (Y : V (B×ι)→J→V ι) (hY : ContDiff ℝ ω Y) :
    ContDiff ℝ ω (liftRows b Y) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ω (includeBlock b ∘ fun x => Y x j)
  exact (includeBlock b).contDiff.comp (contDiff_pi.mp hY j)

omit [DecidableEq ι] in
theorem liftForce_contDiff (b : B) (f : V ι→V ι) (hf : ContDiff ℝ ω f) :
    ContDiff ℝ ω (liftForce b f) := by
  unfold liftForce
  exact (includeBlock b).contDiff.comp (hf.comp (projectBlock b).contDiff)

/-- Exact chain rule for a middle map between arbitrary finite
Euclidean coordinate spaces and two continuous linear maps. -/
theorem jet_clm_both {I K M N : Type*} [Fintype I] [Fintype K] [Fintype M] [Fintype N]
    (E : V K→L[ℝ] V N) (f : V I→V K) (P : V M→L[ℝ] V I) (hf : ContDiff ℝ ω f)
    (x : V M) (n : ℕ) (v : Fin n→V M) :
    jet (E ∘ f ∘ P) x n v = E (jet f (P x) n (fun k=>P (v k))) := by
  have h1 : ContDiff ℝ ω (E∘f) := E.contDiff.comp hf
  simp only [jet,smul_apply,map_smul]
  change (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n ((E ∘ f) ∘ P) x v = _
  rw [P.iteratedFDeriv_comp_right h1 x (by simp),
    E.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
  rfl

/-- Actual spatial force jet equals its true coordinate zero extension
on every slot in the ambient block tensor. -/
theorem lifted_force_coeffTensor (b : B) (f : V ι→V ι) (hf : ContDiff ℝ ω f)
    (x : V (B×ι)) (n : ℕ) :
    coeffTensor (jet (liftForce b f) x n) =
      padTensor (fun _ : PUnit.{1}⊕Fin n=>blockEmbedding b) (coeffTensor (jet f (projectBlock b x) n)) := by
  classical
  funext w
  unfold coeffTensor liftForce
  rw [jet_clm_both _ _ _ hf]
  let e : (s : PUnit.{1}⊕Fin n)→ι↪B×ι := fun _=>blockEmbedding b
  let T := coeffTensor (jet f (projectBlock b x) n)
  change includeBlock b (jet f (projectBlock b x) n (fun k=>projectBlock b (basisDir (w (.inr k)))))
      (w (.inl PUnit.unit)) = padTensor e T w
  by_cases hw : ∃ z,slotsEmbedding e z=w
  · obtain ⟨z,rfl⟩ := hw
    rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
    simp [e,projectBlock_basis,T,coeffTensor]
  · rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hw]
    by_cases ho : (w (.inl PUnit.unit)).1=b
    · have hi : ∃ k : Fin n,(w (.inr k)).1≠b := by
        by_contra h0
        push Not at h0
        apply hw
        refine ⟨fun s=>(w s).2,funext fun s=>?_⟩
        apply Prod.ext
        · cases s with
          | inl u => cases u; exact ho.symm
          | inr k => exact (h0 k).symm
        · rfl
      obtain ⟨k,hk⟩ := hi
      have hzero : (fun j=>projectBlock b (basisDir (w (.inr j)))) k = 0 := by
        simp [projectBlock_basis,hk]
      rw [(jet f (projectBlock b x) n).map_coord_zero k hzero,map_zero]
      rfl
    · rw [includeBlock_apply,ite_eq_right ho]

/-- Input axes retain their full block index, while the output uses
one spatial coordinate. -/
abbrev RowAxes (B ι : Type u) (n : ℕ) : PUnit.{1}⊕Fin n→Type u :=
  Sum.elim (fun _=>ι) (fun _=>B×ι)

/-- Physical coefficients of a genuine multiblock-to-spatial map. -/
def mixedCoeff {n : ℕ} (p : V (B×ι) [×n]→L[ℝ] V ι) : MultiTensor (RowAxes B ι n) :=
  fun w=>p (fun k=>basisDir (w (.inr k))) (w (.inl PUnit.unit))

/-- Output-only padding of a physical multiblock coefficient. -/
def rowEmbedding (b : B) (n : ℕ) : ∀ s,RowAxes B ι n s ↪ B×ι
  | .inl _ => blockEmbedding b
  | .inr _ => Function.Embedding.refl _

instance rowAxesFintype (n : ℕ) (s : PUnit.{1}⊕Fin n) : Fintype (RowAxes B ι n s) := by
  cases s
  · change Fintype ι
    infer_instance
  · change Fintype (B×ι)
    infer_instance

/-- Actual multiblock row coefficients are output-only padding of the
physical Fréchet tensor; all true input coordinates are preserved. -/
theorem lifted_output_coeffTensor (b : B) (g : V (B×ι)→V ι)
    (hg : ContDiff ℝ ω g) (x : V (B×ι)) (n : ℕ) :
    coeffTensor (jet (includeBlock b ∘ g) x n) =
      padTensor (rowEmbedding b n) (mixedCoeff (jet g x n)) := by
  classical
  funext w
  let e := rowEmbedding (ι:=ι) b n
  let T := mixedCoeff (jet g x n)
  have hj (v : Fin n→V (B×ι)) :
      jet (includeBlock b ∘ g) x n v = includeBlock b (jet g x n v) := by
    simpa [Function.comp_def] using
      jet_clm_both (includeBlock b) g (ContinuousLinearMap.id ℝ (V (B×ι))) hg x n v
  change jet (includeBlock b ∘ g) x n (fun k=>basisDir (w (.inr k))) (w (.inl PUnit.unit)) =
    padTensor e T w
  rw [hj]
  by_cases hw : ∃ z,slotsEmbedding e z=w
  · obtain ⟨z,rfl⟩ := hw
    rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_on_range]
    simp only [slotsEmbedding_apply]
    change includeBlock b (jet g x n (fun k=>basisDir (z (.inr k)))) (b,z (.inl PUnit.unit)) = _
    simp [T,mixedCoeff]
  · rw [padTensor,ColdStartV13.ForceCumulantPullback.zeroExtension_off_range _ _ hw]
    by_cases ho : (w (.inl PUnit.unit)).1=b
    · exfalso
      apply hw
      let q : ∀ s,RowAxes B ι n s := fun
        | .inl i => (w (.inl i)).2
        | .inr k => w (.inr k)
      refine ⟨q,funext fun s=>?_⟩
      rcases s with i|k
      · cases i
        apply Prod.ext
        · exact ho.symm
        · rfl
      · rfl
    · rw [includeBlock_apply,ite_eq_right ho]


end
end ColdStartV13.ImplicitRowBlockLift
