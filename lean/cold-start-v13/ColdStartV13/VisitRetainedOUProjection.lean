import ColdStartV13.GaussianSobolev
import ColdStartV13.OUGradientBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional pairing on the genuine OU read while leaving the
position coordinate fixed. The hypothesis identifies the given
lower mark by the actual joint conditional expectation. -/
namespace ColdStartV13.VisitRetainedOUProjection
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def retainedRead (t : ℝ) (z : Ω) : S :=
  (z.1.1,observedPair t (z.1.2,z.2))

theorem retainedRead_measurable : Measurable (fun z : ℝ×Ω => retainedRead z.1 z.2) := by
  unfold retainedRead observedPair ColdStartV13.OUIntegratedMark.clock
  fun_prop

theorem retainedRead_fixed_measurable (t : ℝ) : Measurable (retainedRead (I:=I) t) :=
  retainedRead_measurable.comp (measurable_const.prodMk measurable_id)

def retainedLower (μ : Measure S) (t : ℝ) : Measure S :=
  (μ.prod Γ).map (retainedRead t)

set_option maxHeartbeats 240000 in
theorem retained_projection_pair (μ : Measure S) [IsProbabilityMeasure μ]
    (t : ℝ) (f f₀ g : S → ℝ)
    (hf₀ : StronglyMeasurable f₀) (hg : StronglyMeasurable g)
    (hF : MemLp f 2 μ) (hG : MemLp g 2 (retainedLower μ t))
    (hCE : (μ.prod Γ)[fun z : Ω => f z.1 |
       (inferInstance : MeasurableSpace S).comap (retainedRead t)] =ᵐ[μ.prod Γ]
      fun z : Ω => f₀ (retainedRead t z)) :
    Integrable (fun z => f₀ z*g z) (retainedLower μ t) ∧
    Integrable (fun z : Ω => f z.1*g (retainedRead t z)) (μ.prod Γ) ∧
    (∫ z, f₀ z*g z ∂retainedLower μ t) =
      ∫ y, f y*(∫ z, g (retainedRead t (y,z)) ∂Γ) ∂μ := by
  let ν := μ.prod Γ
  let Y := retainedRead (I:=I) t
  let A := fun z : Ω => f z.1
  let B := fun z : Ω => g (Y z)
  let C := fun z : Ω => f₀ (Y z)
  have hY : Measurable Y := retainedRead_fixed_measurable t
  have hA : MemLp A 2 ν := hF.comp_fst Γ
  have hB : MemLp B 2 ν :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hY.aemeasurable).mp hG
  have hAB : Integrable (A*B) ν := hA.integrable_mul hB
  let m := (inferInstance : MeasurableSpace S).comap Y
  have hm := hY.comap_le
  have hSm : StronglyMeasurable[m] B :=
    (hg.measurable.comp (comap_measurable Y)).stronglyMeasurable
  have hAP := condExp_mul_of_aestronglyMeasurable_right (m:=m) hSm.aestronglyMeasurable
    hAB (hA.integrable (by norm_num))
  have hE : ν[A*B | m] =ᵐ[ν] C*B := hAP.trans (hCE.mono
    (fun z hz => congrArg (fun s => s*B z) hz))
  have he : (∫ z, A z*B z ∂ν) = ∫ z, C z*B z ∂ν :=
    (integral_condExp hm).symm.trans (integral_congr_ae hE)
  have hCB : Integrable (C*B) ν := integrable_condExp.congr hE
  have hI : Integrable (fun z => f₀ z*g z) (retainedLower μ t) :=
    (integrable_map_measure ((hf₀.mul hg).aestronglyMeasurable) hY.aemeasurable).mpr hCB
  refine ⟨hI,hAB,?_⟩
  have hI2 : (∫ z, f₀ z*g z ∂retainedLower μ t) = ∫ z, C z*B z ∂ν := by
    exact integral_map hY.aemeasurable (show AEStronglyMeasurable (fun z => f₀ z*g z) _
      from (hf₀.mul hg).aestronglyMeasurable)
  rw [hI2,←he]
  have hAPB : Integrable (fun z : Ω => f z.1*g (Y z)) ν := hAB
  change (∫ z : Ω, f z.1*g (Y z) ∂μ.prod Γ) = _
  rw [integral_prod _ hAPB]
  simp_rw [integral_const_mul]
  rfl

end
end ColdStartV13.VisitRetainedOUProjection

open ColdStartV13.VisitRetainedOUProjection
#print axioms retained_projection_pair
