import ColdStartV13.VisitRidgeMomentumTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The real positive-definite ridge root is smooth on any smooth PSD
matrix family. Local inversion squares in the full endomorphism space. -/
namespace ColdStartV13.VisitRidgeRootSmooth
open Filter Set Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitSpectralContinuity
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixKlein ColdStartV13.VisitRegularizedKlein
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "EndOf" E:max => (E →L[ℝ] E)

set_option maxHeartbeats 400000 in
theorem root_family_contDiff (A : F → EndOf E) (hA : ∀ x, (A x).IsSymmetric)
    (hS : ContDiff ℝ 2 A) {η : ℝ} (hη : 0 < η)
    (hG : ∀ x v, η*‖v‖^2 ≤ ⟪v,A x v⟫) :
    ContDiff ℝ 2 (fun x => spectralRoot (A x) (hA x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let f := fun X : EndOf E => X*X
  let R := fun x => spectralRoot (A x) (hA x)
  let T := rootSylvester (A x) (hA x) hη (hG x)
  have hApos (y : F) (v : E) : 0 ≤ ⟪v,A y v⟫ :=
    (mul_nonneg hη.le (sq_nonneg _)).trans (hG y v)
  have hSq (y : F) : f (R y) = A y := spectralRoot_square _ _ (hApos y)
  have hcf : ContDiff ℝ 2 f := contDiff_id.mul contDiff_id
  have hDF : HasFDerivAt f T.toContinuousLinearMap (R x) := by
    have hid : HasFDerivAt (fun Z : EndOf E => Z) (ContinuousLinearMap.id ℝ _) (R x) := hasFDerivAt_id _
    have hm := hid.mul' hid
    convert hm using 1
    ext X v
    simp only [add_apply,smul_apply,id_apply]
    change (T X) v = ((R x)*X+X*(R x)) v
    rw [rootSylvester_apply,sylvester_apply]
  have hcR : ContinuousAt R x :=
    (root_family_hasFDerivAt A hA _ x (hS.differentiable (by decide) x).hasFDerivAt hη (hG x)).continuousAt
  let H := hcf.contDiffAt.toOpenPartialHomeomorph f hDF (by decide : (2:WithTop ℕ∞) ≠ 0)
  have hR : R x ∈ H.source := hcf.contDiffAt.mem_toOpenPartialHomeomorph_source hDF (by decide)
  have he : R =ᶠ[𝓝 x] (hcf.contDiffAt.localInverse hDF (by decide : (2:WithTop ℕ∞) ≠ 0)) ∘ A := by
    filter_upwards [hcR.eventually (H.open_source.mem_nhds hR)] with y hy
    change R y = H.symm (A y)
    rw [←hSq y]
    exact (H.left_inv hy).symm
  have hI := hcf.contDiffAt.to_localInverse hDF (by decide : (2:WithTop ℕ∞) ≠ 0)
  rw [hSq x] at hI
  exact (hI.comp x hS.contDiffAt).congr_of_eventuallyEq he

variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
set_option maxHeartbeats 800000 in
theorem ridge_root_family_contDiff (A : F → Mat I) (hS : ContDiff ℝ 2 A)
    (hP : ∀ x, isPSDContraction (A x)) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 2 (fun x => rootCoordinates η (A x)) := by
  have hs (x : F) : (addRidge η (A x)).IsSymmetric := ridge_symmetric η (A x) (hP x).1
  have hA : ContDiff ℝ 2 (fun x => addRidge η (A x)) := by
    unfold addRidge
    have ht : ContDiff ℝ 2 (fun x => toOperator (A x)) := (toOperator (I:=I)).contDiff.comp hS
    exact ht.add (contDiff_const : ContDiff ℝ 2 (fun _ : F => η • (1 : EndOf (EuclideanSpace ℝ I))))
  have hG (x : F) (v : EuclideanSpace ℝ I) : η*‖v‖^2 ≤ ⟪v,addRidge η (A x) v⟫ :=
    ridge_gap η (A x) (fun y => (hP x).2 y |>.1) v
  have h := (toCoordinates (I := I)).contDiff.comp (root_family_contDiff _ hs hA hη hG)
  have Eqr (x : F) : rootCoordinates η (A x) = toCoordinates (spectralRoot (addRidge η (A x)) (hs x)) :=
    rootCoordinates_spectral η (A x) (hP x).1
  simp_rw [Eqr]
  exact h

end
end ColdStartV13.VisitRidgeRootSmooth
