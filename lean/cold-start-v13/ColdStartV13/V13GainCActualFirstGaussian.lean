import ColdStartV13.V13ScheduledAngularC
import ColdStartV13.V13GainCFirstCalculus
import ColdStartV13.V13GainProductSobolev

/-!
# Exact original Gaussian C₁ coefficient order

The first derivative and matrix-column indices are both the two
source Gaussian blocks. The center block remains in the output
and basepoint but has zero entry in the Gaussian displacement.
-/
namespace ColdStartV13.V13GainCFirstActualColumns

open ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13ScheduledAngularC
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainProductSobolev

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def gaussianIndex : (Bool×ι) ↪ (Option Bool×ι) :=
  ⟨fun q=>(some q.1,q.2),by
    intro q v h
    change (some q.1,q.2)=(some v.1,v.2) at h
    exact Prod.ext (Option.some_injective _ (congrArg (fun w : Option Bool×ι=>w.1) h))
      (congrArg (fun w : Option Bool×ι=>w.2) h)⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem gaussianIndex_apply (k : Bool×ι) : gaussianIndex k=(some k.1,k.2) := rfl

@[simp] theorem gaussianInclusion_basis (k : Bool×ι) :
    gaussianInclusion (basisDir k)=basisDir (gaussianIndex k) := by
  change gaussianAsJoint (basisDir k)=basisDir (gaussianIndex k)
  apply PiLp.ext
  rintro ⟨j,i⟩
  cases j <;> simp [gaussianAsJoint,basisDir,EuclideanSpace.single,Prod.ext_iff]

def sourceCField (C : Joint (ι:=ι)→Endo (Option Bool×ι))
    (x : Joint (ι:=ι)) (p : Option Bool×ι) (j : Bool×ι) (y : Noise (ι:=ι)) : ℝ :=
  C (x+gaussianInclusion y) (gaussianInclusion (basisDir j)) p

/-- The exact ∇ coordinate used by the product Sobolev estimate. -/
theorem sourceCField_D (C : Joint (ι:=ι)→Endo (Option Bool×ι))
    (x : Joint (ι:=ι)) (y : Noise (ι:=ι)) (hC : DifferentiableAt ℝ C (x+gaussianInclusion y))
    (ρ : ℝ) (p : Option Bool×ι) (j k : Bool×ι) :
    D ρ k (sourceCField C x p j) y =
      jacobianCoeff (ρ • fderiv ℝ C (x+gaussianInclusion y)) p (gaussianIndex j) (gaussianIndex k) := by
  let P := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Option Bool×ι=>ℝ) p).comp
    (ContinuousLinearMap.apply ℝ (Joint (ι:=ι)) (gaussianInclusion (basisDir j)))
  have hA : HasFDerivAt (fun z : Noise (ι:=ι)=>x+gaussianInclusion z) gaussianInclusion y := by
    rw [show (fun z : Noise (ι:=ι)=>x+gaussianInclusion z) =
      (fun _=>x) + (gaussianInclusion (ι:=ι) : Noise (ι:=ι)→Joint (ι:=ι)) from rfl]
    simpa only [zero_add] using (hasFDerivAt_const x y).add
      ((gaussianInclusion (ι:=ι)).hasFDerivAt (x:=y))
  have h := (P.hasFDerivAt.comp y (hC.hasFDerivAt.comp y hA)).fderiv
  unfold D partialD sourceCField
  rw [show fderiv ℝ (fun y=>C (x+gaussianInclusion y) (gaussianInclusion (basisDir j)) p) y =
      P.comp ((fderiv ℝ C (x+gaussianInclusion y)).comp gaussianInclusion) from h]
  simp [jacobianCoeff,P,PiLp.smul_apply,smul_eq_mul]

/-- A true ambient C first cut gives exactly the Gaussian coefficient
matrix consumed as C₁ by the product bound, not per-direction
estimates tested against different Gaussian laws. -/
theorem actual_sourceCField_first_cut
    (C : Joint (ι:=ι)→Endo (Option Bool×ι)) (x : Joint (ι:=ι)) (y : Noise (ι:=ι))
    (hC : DifferentiableAt ℝ C (x+gaussianInclusion y)) {ρ c : ℝ}
    (h : firstCuts ρ C (x+gaussianInclusion y) c) :
    splitBound (fun p (q : (Bool×ι)×(Bool×ι))=>
      D ρ q.1 (sourceCField C x p q.2) y) c := by
  simp_rw [sourceCField_D C x y hC]
  exact twoCuts_restrict_output gaussianIndex h

end
end ColdStartV13.V13GainCFirstActualColumns
