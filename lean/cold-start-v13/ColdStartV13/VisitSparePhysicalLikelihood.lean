import ColdStartV13.VisitSourceSpareScoreProjection
import ColdStartV13.VisitComplementDensity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
namespace ColdStartV13.VisitSparePhysicalLikelihood
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.RelativeDeBruijn ColdStartV13.HeatEquation ColdStartV13.VisitComplementDensity
noncomputable section
set_option maxHeartbeats 1000000
variable {A I : Type*} [MeasurableSpace A] [Fintype I]
local notation "X" => V I

theorem stdGauss_open : (stdGaussian X).IsOpenPosMeasure := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  have hm := (stdDensity_contDiff (E:=X)).continuous.measurable.ennreal_ofReal
  have hpos : ∀ᵐ x : X ∂(volume : Measure X), ENNReal.ofReal (stdDensity x) ≠ 0 :=
    Eventually.of_forall (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
  exact (withDensity_absolutelyContinuous' hm.aemeasurable hpos).isOpenPosMeasure

def spareLikelihood (K : Kernel A X) (c : ℝ) (m : A→X) (p : ℝ) (z : A×X) : ℝ :=
  Real.exp (ell (sourceSparePrior K (fun _=>c) m z.1) (absoluteGain c p) z.2)

theorem spareLikelihood_measurable (K : Kernel A X) [IsMarkovKernel K] (c : ℝ)
    (m : A→X) (hm : Measurable m) (p : ℝ) :
    Measurable (spareLikelihood K c m p) := by
  let N := sourceSparePrior K (fun _=>c) m
  let β := absoluteGain c p
  let v := 1-β^2
  let : IsMarkovKernel N := sourceSparePrior_markov K measurable_const hm
  let S := retainingMap N (fun q : A×X=>β • q.2)
  have hS : Measurable (fun q : A×X=>β • q.2) := by fun_prop
  let : IsMarkovKernel S := retainingMap_markov N hS
  have hw : Measurable (fun z : (A×X)×X => weight v z.1.2 z.2) := by unfold weight; fun_prop
  let η : Kernel (A×X) X := S.comap Prod.fst measurable_fst
  have hZs : StronglyMeasurable (fun z : A×X=>∫ r,weight v z.2 r ∂S z.1) :=
    hw.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  have hZ := hZs.measurable
  have hEQ : spareLikelihood K c m p = fun z : A×X =>
    Real.exp (Real.log (prefactor X v * (∫ r,weight v z.2 r ∂S z.1)) -
      Real.log (prefactor X 1) + ‖z.2‖^2/2) := by
    funext z
    have h := retainingMap_apply N hS z.1
    unfold spareLikelihood ell density normalizer
    rw [h]
    rfl
  rw [hEQ]
  exact (((measurable_const.mul hZ).log.sub measurable_const).add ((measurable_snd.norm.pow_const 2).div_const 2)).exp

theorem spareLikelihood_law (K : Kernel A X) [IsMarkovKernel K] {c : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (m : A→X) (hm : Measurable m) {p : ℝ} (hp : 10≤p) (z : A) :
    let k := spareLikelihood K c m p
    sourceSpareKernel K (fun _=>c) m p z=(stdGaussian X).withDensity (fun y=>ENNReal.ofReal (k (z,y))) ∧
    ContDiff ℝ 2 (fun y=>Real.log (k (z,y))) := by
  intro k
  let P := sourceSparePrior K (fun _=>c) m z
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) := sourceSparePrior_markov K measurable_const hm
  let : IsProbabilityMeasure P := inferInstance
  have hβ : (absoluteGain c p)^2<1 := by
    have h := physical_noise_lower hc₀ hc₁ hp
    exact sub_pos.mp ((show 0<(1:ℝ)/(2*p) by positivity).trans_le h)
  refine ⟨?_,?_⟩
  · rw [sourceSpareKernel_apply K measurable_const hm p z (by linarith),physical_law_is_absolute_observation]
    exact retainedLaw_eq_tilted_reference_density P hβ
  · change ContDiff ℝ 2 (fun y=>Real.log (Real.exp (ell P (absoluteGain c p) y)))
    simp only [Real.log_exp]
    exact ell_contDiff P hβ
end
end ColdStartV13.VisitSparePhysicalLikelihood
#print axioms ColdStartV13.VisitSparePhysicalLikelihood.spareLikelihood_law
#print axioms ColdStartV13.VisitSparePhysicalLikelihood.spareLikelihood_measurable
