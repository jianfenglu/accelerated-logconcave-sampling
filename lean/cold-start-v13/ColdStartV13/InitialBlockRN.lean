import ColdStartV13.InitialBlockJacobian
import ColdStartV13.InitialBlockReference
import ColdStartV13.LocalJacobianRN

/-! The literal initial comparison map has the literal source
relative-RN log defect, not just an abstract homeomorphism. -/
namespace ColdStartV13.InitialBlockRN
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.InitialBlockCoordinates ColdStartV13.InitialBlockJacobian
open ColdStartV13.InitialBlockReference ColdStartV13.LocalJacobianRN
open ColdStartV13.EntropyJacobian ColdStartV13.ComparisonTableTree
open scoped ENNReal NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : ℕ} {q L : ℝ}

set_option maxHeartbeats 900000 in
theorem initialBlock_source_RN (π : Measure E) [IsProbabilityMeasure π]
    (F : Frame p q L E) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹ < 1)
    (hF : ∀ r : ℝ, 0<r → r≤1 → ContDiff ℝ 1 (F.force r)) (x : E) :
    let B := fun z : E => initialBlock F (x,z)
    let V := initialRefPotential π x
    let Q := ColdStartV13.ExactLMCMixing.quadratic (E:=E) 1
    let ν := initialRefObservation π x
    ((stdGaussian E).map B ≪ ν) ∧
    (fun z => llr ((stdGaussian E).map B) ν (B z)) =ᵐ[stdGaussian E]
      fun z => Real.log (normalizedDensity Q z)-Real.log (normalizedDensity V (B z))-
        Real.log |(fderiv ℝ B z).det| := by
  intro B V Q ν
  let T := (initialBlockFibreHomeomorph F hp hsmall x).toMeasurableEquiv
  have he : (T : E→E) = B := funext (initialBlockFibreHomeomorph_apply F hp hsmall x)
  have hB : ContDiff ℝ 1 B := initialBlock_fibre_contDiff F hF x
  have hT (z : E) : HasFDerivAt T (fderiv ℝ B z) z := by
    rw [he]
    exact ((hB.differentiable one_ne_zero) z).hasFDerivAt
  have hD : Measurable (fun z => |(fderiv ℝ B z).det|) :=
    (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp (hB.continuous_fderiv (by norm_num)))).measurable
  have hDpos (z : E) : 0< |(fderiv ℝ B z).det| := initialBlock_fibre_det_pos F hp hsmall hF x z
  have hQ : Continuous Q := by unfold Q ColdStartV13.ExactLMCMixing.quadratic; fun_prop
  obtain ⟨hIV,hν⟩ := initialRefObservation_gibbs π x
  have hR := localDefect_exact hQ (initialRefPotential_contDiff π x).continuous
    (ColdStartV13.ExactLMCMixing.quadratic_integrable one_pos) hIV T hT hD hDpos
  have hγ : ColdStartV13.GibbsCurvature.gibbs Q = stdGaussian E :=
    ColdStartV13.ExactLMCMixing.gaussian_eq_gibbs_quadratic.symm
  change ν = ColdStartV13.GibbsCurvature.gibbs V at hν
  rw [hγ,← hν] at hR
  refine ⟨?_,?_⟩
  · rw [← he]
    exact hR.1
  · filter_upwards [hR.2] with z hz
    have hzT : T z = B z := congrFun he z
    have hMap : (stdGaussian E).map T = (stdGaussian E).map B :=
      congrArg (fun f : E→E => (stdGaussian E).map f) he
    unfold localDefect at hz
    rwa [hMap,hzT] at hz

end
end ColdStartV13.InitialBlockRN

