import ColdStartV13.ClockLagDifferential
import ColdStartV13.LocalZeroGainRN
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Eq. (lag) for an actual comparison node on the zero-gain clock.
With the entering centre fixed, the reference is exactly the product
Gaussian; the pointwise source RN expression equals this smooth defect. -/
namespace ColdStartV13.LocalZeroGainLag
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainRN ColdStartV13.ClockLagDifferential
open ColdStartV13.ExactLMCMixing ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open scoped ContDiff NNReal InnerProduct

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

def referencePotential (z : E×E) : ℝ := quadratic 1 z.1 + quadratic 1 z.2

def referenceCovector (z : E×E) : (E×E)→L[ℝ]ℝ :=
  ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ E E)) +
  ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ E E))

omit [CompleteSpace E] in
theorem refPotential_derivative (z : E×E) : HasFDerivAt (referencePotential (E:=E)) (referenceCovector z) z := by
  have h (w : E) : HasFDerivAt (quadratic (E:=E) 1) (innerSL ℝ w) w := by
    have h' := HasFDerivAt.inner ℝ (hasFDerivAt_id w) (hasFDerivAt_id w)
    have hf : quadratic (E:=E) 1 = fun y => (1/2:ℝ)*inner ℝ y y := by
      funext y
      unfold quadratic
      rw [real_inner_self_eq_norm_sq]
    rw [hf]
    apply (h'.const_mul (1/2:ℝ)).congr_fderiv
    ext y
    change (1/2:ℝ)*fderivInnerCLM ℝ (w,w) (y,y) = inner ℝ w y
    rw [fderivInnerCLM_apply,real_inner_comm y w]
    ring
  exact ((h z.1).comp z (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).add
    ((h z.2).comp z (ContinuousLinearMap.snd ℝ E E).hasFDerivAt)

omit [CompleteSpace E] in
theorem logReferenceDensity_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (z : E×E) :
    Real.log (referenceDensity z) = -referencePotential z-2*Real.log (partition (quadratic (E:=E) 1)) := by
  let U := quadratic (E:=E) 1
  have hU : Continuous U := by unfold U quadratic; fun_prop
  have hI := quadratic_integrable (E:=E) one_pos
  have hP : 0<partition U := partition_pos hU hI
  rw [referenceDensity, Real.log_mul (density_positive hU hI z.1).ne' (density_positive hU hI z.2).ne']
  simp only [normalizedDensity,referencePotential]
  rw [Real.log_div (Real.exp_pos _).ne' hP.ne',Real.log_div (Real.exp_pos _).ne' hP.ne',
    Real.log_exp,Real.log_exp]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1300000 in
theorem phi0_exact_lag (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t)) (x : E)
    (z v : E×E) (pA : (E×E)→L[ℝ]ℝ) :
    let B := fun y : E×E => phi0 F hr hr1 u (x,y)
    let w := fderiv ℝ B z v
    let N := fun y => Ring.inverse (fderiv ℝ B y)-1
    let J := fun y => Real.log (referenceDensity y)-Real.log (referenceDensity (B y))-
      Real.log (fderiv ℝ B y).det
    fderiv ℝ J z v =
      referenceCovector (B z) w - referenceCovector z w -
        weightedAdjointPair (referenceCovector z) pA N z w + pA (w-v) := by
  intro B w N J
  let C := fun y : E×E => correction F hr hr1 u (x,y)
  have hC : ContDiff ℝ 2 C := (correction_contDiff F hr hr1 u hF (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)
  have hB : ContDiff ℝ 2 B := contDiff_id.sub hC
  have hLipC : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr1 u ∘ fun y : E×E => (x,y))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  let D := fderiv ℝ C z
  have hdc := (hC.differentiable (by norm_num) z).hasFDerivAt
  have hN : ‖D‖<1 := (hdc.le_of_lipschitz hLipC).trans_lt
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have hUnit : IsUnit (1-D) := isUnit_one_sub_of_norm_lt_one (x:=D) hN
  have he : (ContinuousLinearEquiv.ofUnit hUnit.unit : (E×E)→L[ℝ](E×E))=fderiv ℝ B z := by
    have hd : HasFDerivAt B (1-D) z := (hasFDerivAt_id z).sub hdc
    exact hUnit.unit_spec.trans hd.fderiv.symm
  have hInv : (fderiv ℝ B z).IsInvertible := ⟨_,he⟩
  have hpos := (fibreDerivative F hr hr1 u hLip hk
    (fun t ht ht' => (hF t ht ht').of_le (by norm_num)) x z).2
  have hJB : J = defect B referencePotential referencePotential := by
    funext y
    simp only [J,defect,logReferenceDensity_eq]
    ring
  rw [hJB]
  have hLag := exact_lag_differential hB.contDiffAt hInv hpos
    (refPotential_derivative z).differentiableAt (refPotential_derivative (B z)).differentiableAt pA v
  simpa only [(refPotential_derivative z).fderiv,(refPotential_derivative (B z)).fderiv] using hLag

end
end ColdStartV13.LocalZeroGainLag
