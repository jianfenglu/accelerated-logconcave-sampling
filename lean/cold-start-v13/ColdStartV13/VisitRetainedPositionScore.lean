import ColdStartV13.OUIntegratedMark
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Source retained position-score projection. Unlike the momentum score
there is no OU gain factor: the position is retained exactly. -/
namespace ColdStartV13.VisitRetainedPositionScore
open MeasureTheory Filter Set Real InnerProductSpace
open ColdStartV13.OUIntegratedMark (ouMark clock)
open private clock_pos from ColdStartV13.OUIntegratedMark
open ColdStartV13.OUJointMark (heatMark)
open ColdStartV13.GaussianConvolution (posterior)
open scoped RealInnerProductSpace ContDiff Gradient Topology

noncomputable section

variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
 [MeasurableSpace F] [BorelSpace F]

def clockLogLikelihood (t : ℝ) (y o : F) : ℝ := -‖o-Real.exp t • y‖^2/(2*clock t)

def weightedLikelihood (ℓ : E→F→ℝ) (t : ℝ) (y : F) (x : E) (o : F) : ℝ :=
  Real.exp (ℓ x o+clockLogLikelihood t y o)

def lowerLog (γ : Measure F) (ℓ : E→F→ℝ) (t : ℝ) (y : F) (x : E) : ℝ :=
  Real.log (∫ o, weightedLikelihood ℓ t y x o ∂γ)

def upperPositionScore (ℓ : E→F→ℝ) (x : E) (o : F) : E :=
  gradient (fun x' => ℓ x' o) x

def derivativeEnvelope (γ : Measure F) (ℓ : E→F→ℝ) (t : ℝ) (y : F) (x : E) : Prop :=
  ∃ s : Set E, ∃ b : F → ℝ,
    s ∈ 𝓝 x ∧ (∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (weightedLikelihood ℓ t y x') γ) ∧
    Integrable (weightedLikelihood ℓ t y x) γ ∧
    AEStronglyMeasurable (fun o => weightedLikelihood ℓ t y x o •
      fderiv ℝ (fun x' => ℓ x' o) x) γ ∧ Integrable b γ ∧
    (∀ᵐ o ∂γ, ∀ x' ∈ s, ‖weightedLikelihood ℓ t y x' o •
      fderiv ℝ (fun z => ℓ z o) x'‖≤b o)

omit [FiniteDimensional ℝ F] [BorelSpace F] in
theorem position_score_mark_exact (γ : Measure F) [IsProbabilityMeasure γ]
    (ℓ : E→F→ℝ) {t : ℝ} (ht : 0<t) (y : F) (x : E)
    (hℓ : ∀ᵐ o ∂γ, Differentiable ℝ (fun x' => ℓ x' o))
    (hUpper : Integrable (fun o => Real.exp (ℓ x o)) γ)
    (hEnv : derivativeEnvelope γ ℓ t y x) :
    gradient (lowerLog γ ℓ t y) x =
      ouMark (γ.tilted (ℓ x)) (upperPositionScore ℓ x) t y := by
  obtain ⟨s,b,hs,hM,hI,hD,hB,hDom⟩ := hEnv
  let L := clockLogLikelihood t y
  let D := fun x' o => weightedLikelihood ℓ t y x' o • fderiv ℝ (fun z => ℓ z o) x'
  have hDer : ∀ᵐ o ∂γ, ∀ x'∈s, HasFDerivAt (fun z => weightedLikelihood ℓ t y z o) (D x' o) x' := by
    filter_upwards [hℓ] with o ho
    intro x' _
    simpa only [D,weightedLikelihood,L,add_comm] using (((ho x').hasFDerivAt).const_add (L o)).exp
  have hDI : Integrable (D x) γ := hB.mono' hD (hDom.mono fun o ho => ho x (mem_of_mem_nhds hs))
  let Z := ∫ o, weightedLikelihood ℓ t y x o ∂γ
  have hZ : 0<Z := integral_exp_pos hI
  have hA := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hM hI hD hDom hB hDer
  have hlog : fderiv ℝ (lowerLog γ ℓ t y) x = Z⁻¹ • (∫ o, D x o ∂γ) :=
    (hA.log hZ.ne').fderiv
  let G := (toDual ℝ E).symm.toContinuousLinearMap
  change G (fderiv ℝ (lowerLog γ ℓ t y) x) = _
  rw [hlog,map_smul,←G.integral_comp_comm hDI]
  rw [ouMark,heatMark,posterior,Real.sq_sqrt (clock_pos ht).le]
  change Z⁻¹ • ∫ o, G (D x o) ∂γ =
    ∫ o, upperPositionScore ℓ x o ∂(γ.tilted (ℓ x)).tilted L
  rw [tilted_tilted hUpper,integral_tilted,←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun o => by
    change Z⁻¹ • G (weightedLikelihood ℓ t y x o • (fderiv ℝ (fun z => ℓ z o) x)) =
      (Real.exp (ℓ x o+L o)/Z) • G (fderiv ℝ (fun z => ℓ z o) x)
    rw [map_smul,smul_smul,div_eq_mul_inv,mul_comm]
    rfl

end
end ColdStartV13.VisitRetainedPositionScore
