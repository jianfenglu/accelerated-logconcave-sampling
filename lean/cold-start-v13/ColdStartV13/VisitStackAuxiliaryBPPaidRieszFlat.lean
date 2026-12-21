import ColdStartV13.GaussianSobolev
import Mathlib.Analysis.InnerProductSpace.Dual

namespace ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open scoped RealInnerProductSpace
noncomputable section

/-- Exact native coordinate representation of a scalar covector as
its Euclidean Riesz vector, with no dimension-dependent factor. -/
theorem riesz {I : Type*} [Fintype I] [DecidableEq I] (Q : V I→L[ℝ]ℝ) :
    WithLp.toLp 2 (fun i=>Q (basisDir i))=(toDual ℝ (V I)).symm Q := by
  apply PiLp.ext
  intro i
  change Q (basisDir i)=((toDual ℝ (V I)).symm Q) i
  have h : inner ℝ ((toDual ℝ (V I)).symm Q) (EuclideanSpace.single i (1:ℝ))=
      Q (basisDir i) := toDual_symm_apply
  rw [EuclideanSpace.inner_single_right,one_mul,conj_trivial] at h
  exact h.symm

end
end ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat
#print axioms ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat.riesz
