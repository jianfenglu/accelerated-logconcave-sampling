import ColdStartV13.VisitPhysicalMomentumMatrix







/-! The Appendix B spectral price for the genuine averaged spare
momentum matrix, not an abstract matrix-valued comparison. -/
namespace ColdStartV13.VisitPhysicalPayoffSupport
open Real MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitGaussianFibreClock
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumPair
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockMatrixTest



open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.HeatMarkCoupling
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
local notation "Ω" => (V I×V I)×V I

theorem moment_payoff_product_eq (μ : Measure (V I)) [IsProbabilityMeasure μ] (f : V I → Mat I) (c v p : ℝ) :
    physicalMomentumPayoff μ f c v p =
      ∫ z : Ω, momentumPair (physicalMomentumPotential μ c p)
        (ouObserved (ouPrecisionClock c v p) z) (f (priorPoint z))
         ∂(coupledLaw (physicalMomentumLaw μ c v)) := by
  let K := fun z : V I×V I =>
    momentumPair (physicalMomentumPotential μ c p) (physicalMatrixObserver c v (p,z)) (f z.1)
  let ν := (physicalMomentumLaw μ c v).prod (stdGaussian (V I))
  have : IsProbabilityMeasure (physicalMomentumLaw μ c v) := by
    unfold physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure ν := by unfold ν; infer_instance
  change (∫ z, K z ∂ν) = ∫ z : Ω, K z.1 ∂ν.prod (stdGaussian (V I))
  rw [integral_fun_fst (f:=K)]
  simp only [probReal_univ,one_smul]

theorem physicalMomentPayoff_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v)
    {f : V I → Mat I} (hf : StronglyMeasurable f) {C : ℝ} (hF : ∀ x, ‖f x‖ ≤ C) :
    IntegrableOn (physicalMomentumPayoff μ f c v) (Icc a u) := by
  let ν := physicalMomentumLaw μ c v
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let χ := fun _ : ℝ => (1:ℝ)
  have hI := physicalClockMatrixKernel_integrable μ (χ:=χ) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) hc₀ hc₁ ha hu huv
  let B := fun x => markFunctional (f x)
  have hb : StronglyMeasurable B := markFunctional_continuous.comp_stronglyMeasurable hf
  have hc (x : V I) : ‖B x‖ ≤ (Fintype.card I:ℝ)^2*C :=
    (markFunctional_norm (f x)).trans (mul_le_mul_of_nonneg_left (hF x) (sq_nonneg _))
  refine ((upperAverage_payoff _ ν _ _ hI B hb hc).1).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  unfold physicalMomentumPayoff
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change markFunctional (f z.1) ((1:ℝ) • fibreQ μ (absoluteGain c) (physicalStd c)
      (p,physicalMatrixObserver c v (p,z))) = _
    rw [one_smul,fibreQ_is_actual μ hc₀ hc₁ (ha.trans hp.1),markFunctional_apply]
    rfl

end
end ColdStartV13.VisitPhysicalPayoffSupport
