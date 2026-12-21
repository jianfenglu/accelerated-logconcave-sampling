import ColdStartV13.ForceTestedFrechet
import ColdStartV13.RegSpaceSplitLabels
import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowTaylor

/-!
# Exact coordinate identification of the posterior force Fréchet jets
-/

namespace ColdStartV13.RegSpaceForceIdentity

open Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceCumulantPullback ColdStartV13.ForceTestedFrechet
open ColdStartV13.RegSpaceSplitLabels ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.CumulantMajorant
open private ColdStartV13.ForceTestedFrechet.physicalForce_eq_fderiv_smoothed from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ForceTestedFrechet.testedPhysicalTensor_eq_potential from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual physical vector force, equal pointwise to the normalized
posterior expectation of the original gradient. -/
def posteriorForce (F : V ι→ℝ) (r : ℝ) : V ι→V ι :=
  gradient (smoothedPotential (gibbs F) r)

omit [DecidableEq ι] in
theorem posteriorForce_inner (F : V ι→ℝ) {a : NNReal}
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y w : V ι) :
    inner ℝ w (posteriorForce F r y) = physicalForce (gibbs F) r F w y := by
  rw [posteriorForce,real_inner_comm,inner_gradient_left,
    ColdStartV13.ForceTestedFrechet.physicalForce_eq_fderiv_smoothed F hF hL hZ hr]

theorem smoothedPotential_contDiff_omega (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ω (smoothedPotential (gibbs F) r) := by
  let _ : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  apply contDiff_iff_contDiffAt.mpr
  intro y
  simpa only [zero_add] using (shiftedPotential_analytic (gibbs F) F ha hF hL hr 0 y).contDiffAt

theorem posteriorForce_contDiff (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r) :
    ContDiff ℝ ω (posteriorForce F r) :=
  (toDual ℝ (V ι)).symm.toContinuousLinearEquiv.contDiff.comp
    ((smoothedPotential_contDiff_omega F ha hF hL hZ hr).fderiv_right (by simp))

/-- Actual arbitrary vector test of each normalized force jet,
without assuming a repeated-direction or covariance formula. -/
theorem posteriorForce_jet_test (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y w : V ι) (n : ℕ) (v : Fin n→V ι) :
    inner ℝ w (jet (posteriorForce F r) y n v) =
      (n.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ n
        (fun d=>physicalForce (gibbs F) r F w (y+d)) 0 v := by
  let A := innerSL ℝ w
  have hp : ContDiff ℝ ω (posteriorForce F r) := posteriorForce_contDiff F ha hF hL hZ hr
  have hA : A ∘ posteriorForce F r = physicalForce (gibbs F) r F w :=
    funext fun y=>posteriorForce_inner F hF hL hZ hr y w
  change A (jet (posteriorForce F r) y n v)=_
  simp only [jet,smul_apply,map_smul,smul_eq_mul]
  rw [iteratedFDeriv_comp_add_left,add_zero,← hA,
    A.iteratedFDeriv_comp_left hp.contDiffAt (by simp)]
  rfl

private theorem inner_basis_coord (x : V ι) (i : ι) : inner ℝ (basisDir i) x = x i := by
  rw [PiLp.inner_apply]
  simp [basisDir,EuclideanSpace.single]

/-- Coordinate coefficient of the actual vector force is the
normalized physical output-tested derivative on basis directions. -/
theorem posteriorForce_coeffTensor (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y : V ι) (n : ℕ) (z : PUnit.{1}⊕Fin n→ι) :
    coeffTensor (jet (posteriorForce F r) y n) z =
      (n.factorial:ℝ)⁻¹*testedPhysicalTensor (gibbs F) r F y
        (basisDir (z (.inl PUnit.unit))) n (fun k=>z (.inr k)) := by
  unfold coeffTensor testedPhysicalTensor
  rw [← inner_basis_coord]
  exact posteriorForce_jet_test F ha hF hL hZ hr y _ n _

/-- Slot labels put the original force output last, where the
smoothed scalar potential gains one Fréchet derivative. -/
def lastLabels (n : ℕ) : Fin (n+1) ≃ (PUnit.{1}⊕Fin n) :=
  (finSuccEquivLast (n:=n)).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _))

@[simp] theorem lastLabels_last (n : ℕ) : lastLabels n (Fin.last n)=.inl PUnit.unit := by
  simp [lastLabels]

@[simp] theorem lastLabels_input (n : ℕ) (i : Fin n) : lastLabels n i.castSucc=.inr i := by
  simp [lastLabels]

/-- The complete physical force tensor is exactly the scalar
smoothed-potential tensor, with original score/output last. -/
theorem posteriorForce_coeffScalar (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y : V ι) (n : ℕ) (z : PUnit.{1}⊕Fin n→ι) :
    coeffTensor (jet (posteriorForce F r) y n) z =
      (n.factorial:ℝ)⁻¹*iteratedFDeriv ℝ (n+1) (smoothedPotential (gibbs F) r) y
        (fun k=>basisDir (z (lastLabels n k))) := by
  rw [posteriorForce_coeffTensor F ha hF hL hZ hr,
    ColdStartV13.ForceTestedFrechet.testedPhysicalTensor_eq_potential F ha hF hL hZ hr,
    iteratedFDeriv_comp_add_left,add_zero]
  congr 2
  funext k
  refine Fin.lastCases ?_ (fun i=>?_) k <;> simp

/-- All physical coordinate slots, including the force output, are
exactly symmetric. -/
theorem posteriorForce_coeffSymmetric (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume) {r : ℝ} (hr : 0<r)
    (y : V ι) (n : ℕ) (π : Equiv.Perm (PUnit.{1}⊕Fin n)) (z : PUnit.{1}⊕Fin n→ι) :
    coeffTensor (jet (posteriorForce F r) y n) (z∘π) =
      coeffTensor (jet (posteriorForce F r) y n) z := by
  simp only [posteriorForce_coeffScalar F ha hF hL hZ hr]
  let e := ((lastLabels n).trans π).trans (lastLabels n).symm
  have he : (fun k=>basisDir ((z∘π) (lastLabels n k))) =
    (fun k=>basisDir (z (lastLabels n k))) ∘ e := by
    funext k
    simp [e]
  rw [he,((smoothedPotential_contDiff_omega F ha hF hL hZ hr).contDiffAt).iteratedFDeriv_comp_perm]

end
end ColdStartV13.RegSpaceForceIdentity
