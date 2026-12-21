import ColdStartV13.VisitImpulseNativeParameterizedTapeKernel
import ColdStartV13.VisitImpulseNativeTypedCovector
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitLengthDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The actual Av source on sampled length, old position, analysis
precision, and the same conditional raw tape. The survival-weighted
source is not used in the entropy mean. -/
namespace ColdStartV13.VisitImpulseNativeTrueAvSource
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.OuterTableColumns
open ColdStartV13.VisitImpulseNativeTypedCovector
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

abbrev Param (d : ℕ) := (ℝ × Space d) × ℝ

def parameters (C : Data d) (step : ℕ) (Λ : Measure (X × X)) : Measure (Param d) :=
  ((VisitLengthDensity.law d step).prod Λ.fst).prod (bracketMeasure (C.L : ℝ))

instance parameters_prob (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] :
    IsProbabilityMeasure (parameters C step Λ) := by
  let : IsProbabilityMeasure (bracketMeasure (C.L : ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  unfold parameters
  infer_instance

/-- Totalized only outside the physical support used in Av. -/
def sRead (h : Param d) : ℝ := max 0 (min (1/16) h.1.1)
def pRead (h : Param d) : ℝ := max 10 h.2
def gainRead (h : Param d) : ℝ := gain (pRead h)

theorem sRead_mem (h : Param d) : sRead h ∈ Icc (0 : ℝ) (1/16) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem sRead_eq (h : Param d) (hs : h.1.1 ∈ Icc (0 : ℝ) (1/16)) : sRead h = h.1.1 := by
  unfold sRead
  rw [min_eq_right hs.2,max_eq_right hs.1]

def coeff (C : Data d) (ζ : Reduction C.p C.H) (h : Param d) : Fin (Total C.p C.H+1) → ℝ :=
  full (gainRead h) (retained C.p C.H ζ (sRead h))

theorem gain_meas : Measurable (gainRead (d:=d)) := by
  have h : Measurable (fun t : ℝ => gain t) := by unfold gain; fun_prop
  exact h.comp (measurable_const.max measurable_snd)

theorem coeff_meas (C : Data d) (ζ : Reduction C.p C.H) (j : Fin (Total C.p C.H+1)) :
    Measurable (fun h => coeff C ζ h j) := by
  have hs : Measurable (sRead (d:=d)) :=
    measurable_const.max (measurable_const.min (measurable_fst.comp measurable_fst))
  have ha (i : Fin (Total C.p C.H)) : Measurable (fun h => retained C.p C.H ζ (sRead h) i) :=
    hs.mul_const (bare C.p C.H ζ i)
  induction j using Fin.lastCases with
  | cast i => simpa only [coeff,full,Fin.lastCases_castSucc] using ha i
  | last =>
    have hm : Measurable (fun h => mass (retained C.p C.H ζ (sRead h))) :=
      Finset.measurable_fun_sum _ (fun i _ => (ha i).pow_const (2 : ℕ))
    simpa only [coeff,full,Fin.lastCases_last,Pi.sub_apply] using
      (((gain_meas (d:=d)).pow_const (2 : ℕ)).sub hm).sqrt

theorem gain_bounds (h : Param d) : 0 < gainRead h ∧ (gainRead h)^2 < 1 := by
  have h := physical_gain (show (10 : ℝ) ≤ pRead h from le_max_left _ _)
  exact ⟨h.1,h.2.2⟩

theorem coeff_norm (C : Data d) (ζ : Reduction C.p C.H) (h : Param d) :
    (∑ j, coeff C ζ h j^2) = (gainRead h)^2 := by
  have hg := physical_gain (show (10 : ℝ) ≤ pRead h from le_max_left _ _)
  have hp : 0 < 1+pRead h := by have hh : (10 : ℝ) ≤ pRead h := le_max_left _ _; linarith
  have hh : (1/2 : ℝ) ≤ (gainRead h)^2 := by
    change (1/2 : ℝ) ≤ (gain (pRead h))^2
    rw [hg.2.1,le_div_iff₀ hp]
    linarith only [show (10 : ℝ) ≤ pRead h from le_max_left _ _]
  exact (initial_path C.p1 ζ (sRead_mem h) hh).1

def prior (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] : Kernel (Param d) X :=
  Λ.condKernel.comap (fun h => h.1.2) (measurable_snd.comp measurable_fst)

instance prior_markov (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] : IsMarkovKernel (prior Λ) := by
  unfold prior
  infer_instance

def tape (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Kernel (Param d) (Raw C) :=
  VisitImpulseNativeParameterizedTapeKernel.kernel (prior Λ) gainRead (coeff C ζ)

theorem tape_apply (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (h : Param d) :
    tape C Λ ζ h = VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ (sRead h) (pRead h) := by
  have h' := VisitImpulseNativeParameterizedTapeKernel.kernel_apply (prior Λ) gainRead gain_meas
    (fun h => (gain_bounds h).1) (fun h => (gain_bounds h).2) (coeff C ζ) (coeff_meas C ζ) (coeff_norm C ζ) h
  simpa only [tape,prior,Kernel.comap_apply,VisitImpulseNativeTypedCovector.law,coeff,gainRead] using h'

instance tape_markov (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : IsMarkovKernel (tape C Λ ζ) :=
  VisitImpulseNativeParameterizedTapeKernel.markov (prior Λ) gainRead gain_meas
    (fun h => (gain_bounds h).1) (fun h => (gain_bounds h).2) (coeff C ζ) (coeff_meas C ζ) (coeff_norm C ζ)

def joint (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measure (Param d × Raw C) := parameters C step Λ ⊗ₘ tape C Λ ζ

instance joint_prob (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : IsProbabilityMeasure (joint C step Λ ζ) := by
  unfold joint
  infer_instance

theorem integral_joint (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (f : Param d × Raw C → ℝ) (hf : Integrable f (joint C step Λ ζ)) :
    (∫ z, f z ∂joint C step Λ ζ) = ∫ h,∫ y, f (h,y)
      ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ (sRead h) (pRead h)
      ∂parameters C step Λ := by
  rw [joint,Measure.integral_compProd hf]
  simp only [tape_apply]

theorem lintegral_joint (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (f : Param d × Raw C → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂joint C step Λ ζ) = ∫⁻ h,∫⁻ y, f (h,y)
      ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ (sRead h) (pRead h)
      ∂parameters C step Λ := by
  rw [joint,Measure.lintegral_compProd hf]
  simp only [tape_apply]

end
end ColdStartV13.VisitImpulseNativeTrueAvSource
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSource.tape_apply
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSource.integral_joint
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSource.lintegral_joint
