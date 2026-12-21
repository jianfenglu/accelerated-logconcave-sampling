import ColdStartV13.ClockWeightedDivergence
import ColdStartV13.ClockDifferentiatedExpectation
import ColdStartV13.ClockLagDifferential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! The sign-exact weighted pair for a moving diffeomorphism.
The trace in the clock derivative is removed by integrating the
divergence of the pulled velocity, not by dropping a Jacobian term. -/
namespace ColdStartV13.ClockWeightedPair
open MeasureTheory Filter Set
open ColdStartV13.ClockDifferentiatedExpectation
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockLagDifferential
open scoped ContDiff
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B]

def pull (M : B→B→L[ℝ] B) (v : B→B) (z : B) : B := M z (v z)

def traceVelocity (M : B→B→L[ℝ] B) (v : B→B) (z : B) : ℝ :=
  LinearMap.trace ℝ B ((M z).comp (fderiv ℝ v z)).toLinearMap

/-- The pushed conditional relative score paired with an output
direction; U is the actual input potential, W the output reference. -/
def pairedScore (Φ : B→B) (U W : B→ℝ) (M : B→B→L[ℝ] B) (z w : B) : ℝ :=
  fderiv ℝ W (Φ z) w - fderiv ℝ U z (M z w) + rowDivergence M z w

omit [MeasurableSpace B] [BorelSpace B] in
omit [FiniteDimensional ℝ B] in
theorem pulled_divergence
    {M : B→B→L[ℝ] B} {v : B→B} {z : B}
    (hM : DifferentiableAt ℝ M z) (hv : DifferentiableAt ℝ v z) :
    divergence (pull M v) z = traceVelocity M v z + rowDivergence M z (v z) := by
  let A := ContinuousLinearMap.apply ℝ B (v z)
  have hd : fderiv ℝ (fun y => M y (v z)) z = A.comp (fderiv ℝ M z) :=
    (A.hasFDerivAt.comp z hM.hasFDerivAt).fderiv
  unfold divergence traceVelocity rowDivergence pull
  rw [fderiv_clm_apply hM hv,hd]
  exact map_add _ _ _

set_option maxHeartbeats 1000000 in
theorem actual_weighted_clock_pair (base : Measure B) [base.IsAddHaarMeasure]
    (Φ : B→B) (U W : B→ℝ) (M : B→B→L[ℝ] B) (v : B→B)
    (hU : Differentiable ℝ U) (hM : Differentiable ℝ M) (hv : Differentiable ℝ v)
    (hZ : Integrable (fun z => Real.exp (-U z)) base)
    (hScore : MemLp (fderiv ℝ U) 2 (law base U))
    (hPull : MemLp (pull M v) 2 (law base U))
    (hDP : Integrable (fun z => ‖fderiv ℝ (pull M v) z‖) (law base U))
    (hTr : Integrable (traceVelocity M v) (law base U))
    (hWV : Integrable (fun z => fderiv ℝ W (Φ z) (v z)) (law base U)) :
    Integrable (fun z => pairedScore Φ U W M z (v z)) (law base U) ∧
    (∫ z, fderiv ℝ W (Φ z) (v z) - traceVelocity M v z ∂law base U) =
      ∫ z, pairedScore Φ U W M z (v z) ∂law base U := by
  have hP : Differentiable ℝ (pull M v) := hM.clm_apply hv
  have hIbp := divergence_weighted_ibp base U (pull M v) hU hP hZ hScore hPull hDP
  have hS : Integrable (fun z => fderiv ℝ U z (pull M v z)) (law base U) := by
    refine (hScore.norm.integrable_mul hPull.norm).mono'
      ((ContinuousLinearMap.apply ℝ ℝ (E:=B)).flip.aestronglyMeasurable_comp₂
        hScore.aestronglyMeasurable hPull.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => (fderiv ℝ U z).le_opNorm _
  let d := fun z => rowDivergence M z (v z)
  have hDiv : Integrable (divergence (pull M v)) (law base U) := by
    refine (hDP.const_mul ‖ClockDifferentiatedExpectation.traceCLM (E:=B)‖).mono' ?_ ?_
    · exact (((ClockDifferentiatedExpectation.traceCLM (E:=B)).continuous.measurable).comp
        (measurable_fderiv ℝ (pull M v))).aestronglyMeasurable
    · exact Eventually.of_forall fun z => ClockDifferentiatedExpectation.trace_abs_bound _
  have hD : Integrable d (law base U) :=
    (hDiv.sub hTr).congr (Eventually.of_forall fun z => by
      change divergence (pull M v) z-traceVelocity M v z = d z
      rw [pulled_divergence (hM z) (hv z),add_sub_cancel_left])
  have he : divergence (pull M v) = traceVelocity M v+d :=
    funext (fun z => pulled_divergence (hM z) (hv z))
  rw [he] at hIbp
  change (∫ z, traceVelocity M v z+d z ∂law base U) = _ at hIbp
  rw [integral_add hTr hD] at hIbp
  have hr : (fun z => pairedScore Φ U W M z (v z)) =
      ((fun z => fderiv ℝ W (Φ z) (v z))-(fun z => fderiv ℝ U z (pull M v z)))+d := rfl
  refine ⟨hr.symm ▸ ((hWV.sub hS).add hD),?_⟩
  have hR := integral_add (hWV.sub hS) hD
  have hRI := integral_sub hWV hS
  have hL := integral_sub hWV hTr
  calc
    _ = (∫ z, fderiv ℝ W (Φ z) (v z) ∂law base U) -
        ∫ z, traceVelocity M v z ∂law base U := hL
    _ = ((∫ z, fderiv ℝ W (Φ z) (v z) ∂law base U) -
        ∫ z, fderiv ℝ U z (pull M v z) ∂law base U) + ∫ z, d z ∂law base U := by
      linarith only [hIbp]
    _ = (∫ z, fderiv ℝ W (Φ z) (v z)-fderiv ℝ U z (pull M v z) ∂law base U) +
        ∫ z, d z ∂law base U := by rw [hRI]
    _ = _ := by
      rw [hr]
      exact hR.symm

end
end ColdStartV13.ClockWeightedPair
