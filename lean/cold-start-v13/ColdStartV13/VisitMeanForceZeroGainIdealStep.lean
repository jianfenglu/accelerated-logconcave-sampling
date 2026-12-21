import ColdStartV13.VisitMeanForceCenterBayesCompose
import ColdStartV13.GainSkewScalar

namespace ColdStartV13.VisitMeanForceZeroGainIdealStep
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatLawSemigroup ColdStartV13.HeatEndpoint
open ColdStartV13.GaussianPosterior ColdStartV13.VisitShift ColdStartV13.GainSkewScalar
open scoped ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The literal ideal local center kernel at the old radius r and
physical radius ratio R. Its Gaussian radius matches precisely the
axis-angle update used by the actual numerical fitting theorem. -/
def kernel (ρ : Measure E) [IsProbabilityMeasure ρ] (r R : ℝ) : Kernel E E :=
  let p := heatLaw ρ ((r*R)^2)
  letI : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ ((r*R)^2)
  posteriorKernel p (r*endpoint R)

theorem apply_kernel (ρ : Measure E) [IsProbabilityMeasure ρ] (r R : ℝ) (x : E) :
    kernel ρ r R x=HeatEquation.posterior (heatLaw ρ ((r*R)^2)) ((r*endpoint R)^2) x := by
  let _ : IsProbabilityMeasure (heatLaw ρ ((r*R)^2)) := isProbabilityMeasure_heatLaw ρ _
  simp only [kernel,posteriorKernel_apply,GaussianConvolution.posterior,HeatEquation.posterior]

theorem markov (ρ : Measure E) [IsProbabilityMeasure ρ] {r R : ℝ}
    (hr : 0<r) (hR : 0<R) (hR₁ : R≤1/2) :
    IsMarkovKernel (kernel ρ r R) := by
  have hg : 0<endpoint R := (local_clock_gain hR hR₁).1
  let _ : IsProbabilityMeasure (heatLaw ρ ((r*R)^2)) := isProbabilityMeasure_heatLaw ρ _
  unfold kernel
  exact posteriorKernel_markov _ (mul_pos hr hg)

/-- Original exact conditioned center marginals telescope in actual
chronological order, directly through the true heat semigroup. -/
theorem actual (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E) {r R : ℝ}
    (hr : 0<r) (hr₁ : r<1) (hR : 0<R) (hR₁ : R≤1/2) :
    kernel ρ r R ∘ₘ HeatEquation.posterior (heatLaw ρ (r^2)) (1-r^2) x =
      HeatEquation.posterior (heatLaw ρ ((r*R)^2)) (1-(r*R)^2) x := by
  let g := endpoint R
  let a := (r*R)^2
  let b := (r*g)^2
  let p := heatLaw ρ a
  let : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ a
  have hg : 0<g := (local_clock_gain hR hR₁).1
  have ha : 0<a := sq_pos_of_pos (mul_pos hr hR)
  have hb : 0<b := sq_pos_of_pos (mul_pos hr hg)
  have hRG : R^2+g^2=1 := by
    change R^2+(Real.sqrt (1-R^2))^2=1
    rw [Real.sq_sqrt (by nlinarith only [hR₁,hR,mul_nonneg hR.le (sub_nonneg.mpr hR₁)])]
    ring
  have hSum : a+b=r^2 := by dsimp only [a,b];rw [mul_pow,mul_pow,←mul_add,hRG,mul_one]
  have hS : 0<1-r^2 := by nlinarith only [hr,hr₁,mul_pos hr (sub_pos.mpr hr₁)]
  have hK : kernel ρ r R=posteriorKernel p (Real.sqrt b) := by
    rw [show Real.sqrt b=r*g from Real.sqrt_sq (mul_pos hr hg).le]
    rfl
  have hHeat : heatLaw p b=heatLaw ρ (r^2) := by
    unfold p
    rw [heatLaw_add ρ ha.le hb.le,hSum]
  rw [hK,←hHeat]
  change posteriorKernel p (Real.sqrt b) ∘ₘ HeatEquation.posterior (heatLaw p b) (1-r^2) x =
    HeatEquation.posterior p (1-a) x
  rw [VisitMeanForceCenterBayesCompose.posterior_comp_heat p x hb hS]
  congr 1
  linarith only [hSum]
end
end ColdStartV13.VisitMeanForceZeroGainIdealStep
#print axioms ColdStartV13.VisitMeanForceZeroGainIdealStep.apply_kernel
#print axioms ColdStartV13.VisitMeanForceZeroGainIdealStep.markov
#print axioms ColdStartV13.VisitMeanForceZeroGainIdealStep.actual
