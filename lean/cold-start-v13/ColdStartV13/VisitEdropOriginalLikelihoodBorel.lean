import ColdStartV13.VisitEdropContinuousDensityKernel
import ColdStartV13.VisitActualUniformGainLikelihood
import ColdStartV13.ComparisonEndpointKernels

namespace ColdStartV13.VisitEdropOriginalLikelihoodBorel
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitComplementDensity
open scoped ENNReal
noncomputable section
variable {d p : ℕ} {q L : ℝ}
local notation "X" => Space d

def gain (w : ℝ) : ℝ := precisionGain (max 10 w)

def read (z : ℝ×((X×X)×X)) : Joint X :=
  let β := gain z.1
  WithLp.toLp 2 (observeMomentum β (Real.sqrt (1-β^2)) z.2)

theorem read_measurable : Measurable (read (d:=d)) := by
  have h : Measurable (fun z : ℝ×((X×X)×X) =>
      observeMomentum (gain z.1) (Real.sqrt (1-(gain z.1)^2)) z.2) := by
    unfold observeMomentum gain precisionGain
    fun_prop
  exact (WithLp.measurable_toLp 2 (X×X)).comp h

def kernel (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : Kernel ℝ (Joint X) :=
  parameterMap (Kernel.const ℝ (Λ.prod (stdGaussian X))) read read_measurable

instance kernel_markov (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    IsMarkovKernel (kernel Λ) := by unfold kernel; infer_instance

theorem eval (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (w : ℝ) :
    kernel Λ w = (momentumObservedLaw Λ (gain w) (Real.sqrt (1-(gain w)^2))).map (WithLp.toLp 2) := by
  have ho : Measurable (observeMomentum (E:=X) (gain w) (Real.sqrt (1-(gain w)^2))) := by
    unfold observeMomentum
    fun_prop
  unfold kernel
  rw [parameterMap_apply,Kernel.const_apply,momentumObservedLaw,
    Measure.map_map (WithLp.measurable_toLp 2 (X×X)) ho]
  rfl

private theorem gamma_open : (stdGaussian (Joint X)).IsOpenPosMeasure := by
  let γ := stdGaussian (Joint X)
  change γ.IsOpenPosMeasure
  unfold γ
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  have hM : Measurable (fun x : Joint X=>ENNReal.ofReal (stdDensity x)) :=
    (stdDensity_contDiff (E:=Joint X)).continuous.measurable.ennreal_ofReal
  have hP : ∀ᵐ x : Joint X ∂(volume : Measure (Joint X)),ENNReal.ofReal (stdDensity x)≠0 :=
    ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
  exact (withDensity_absolutelyContinuous' hM.aemeasurable hP).isOpenPosMeasure

/-- A single Borel choice in (precision, retained position/momentum) for
the genuine scheduled refreshed phase. At every physical precision this
has the original pointwise positive C² likelihood and exact law. -/
theorem actual (F : Frame p q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    ∃ k : ℝ→Joint X→ℝ, Measurable (Function.uncurry k) ∧
      (∀ w,ContDiff ℝ 2 (k w) ∧ (∀ z,0<k w z)) ∧
      (∀ w≥10,(momentumObservedLaw Λ (precisionGain w) (Real.sqrt (1-(precisionGain w)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k w)) := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let K := kernel Λ
  let γ := stdGaussian (Joint X)
  let : γ.IsOpenPosMeasure := gamma_open
  have h (w : ℝ) : ∃ k : Joint X→ℝ,ContDiff ℝ 2 k ∧ (∀z,0<k z) ∧ K w=densityLaw γ k := by
    obtain ⟨k,hS,hP,hL,_⟩ := actual_uniform_gain_likelihood (grid:=1) F depth hξ history jstep
      (show (10:ℝ)≤max 10 w from le_max_left _ _)
    exact ⟨k,hS,hP,(eval Λ w).trans hL⟩
  choose k hk using h
  have hm : Measurable (Function.uncurry k) :=
    VisitEdropContinuousDensityKernel.density_measurable γ K k
      (fun w=>(hk w).1.continuous) (fun w z=>((hk w).2.1 z).le) (fun w=>(hk w).2.2)
  refine ⟨k,hm,fun w=>⟨(hk w).1,(hk w).2.1⟩,?_⟩
  intro w hw
  have hl := (eval Λ w).symm.trans (hk w).2.2
  rwa [gain,max_eq_right hw] at hl

end
end ColdStartV13.VisitEdropOriginalLikelihoodBorel
#print axioms ColdStartV13.VisitEdropOriginalLikelihoodBorel.eval
#print axioms ColdStartV13.VisitEdropOriginalLikelihoodBorel.actual
