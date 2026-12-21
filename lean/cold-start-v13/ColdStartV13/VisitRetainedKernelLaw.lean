import ColdStartV13.VisitRetainedOUProjection
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap

/-! A true retained projection of a disintegrated upper joint law:
the position marginal stays fixed, and each retained momentum
conditional undergoes the canonical Gaussian read. -/
namespace ColdStartV13.VisitRetainedKernelLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitRetainedOUProjection
open scoped ENNReal

noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def lowerMomentumKernel (κ : Kernel (V I) (V I)) (t : ℝ) : Kernel (V I) (V I) :=
  (κ.prod (Kernel.const (V I) Γ)).map (observedPair t)

theorem lowerMomentumKernel_apply (κ : Kernel (V I) (V I)) [IsMarkovKernel κ]
    (t : ℝ) (x : V I) :
    lowerMomentumKernel κ t x = ((κ x).prod Γ).map (observedPair t) := by
  have hObs : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  rw [lowerMomentumKernel,Kernel.map_apply _ hObs,Kernel.prod_apply,Kernel.const_apply]

set_option maxHeartbeats 190000 in
theorem retained_lower_measure_disintegration (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ] (t : ℝ) :
    retainedLower (ν ⊗ₘ κ) t = ν ⊗ₘ lowerMomentumKernel κ t := by
  have hRead : Measurable (retainedRead (I:=I) t) := retainedRead_fixed_measurable t
  have hObs : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  have hl (x : V I) : IsProbabilityMeasure (lowerMomentumKernel κ t x) := by
    rw [lowerMomentumKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance
  have : IsMarkovKernel (lowerMomentumKernel κ t) := ⟨hl⟩
  ext s hs
  let F := s.indicator (fun _ : S => (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hs
  have hF0 (ζ : Measure S) : (∫⁻ w, F w ∂ζ) = ζ s := by
    change (∫⁻ w, s.indicator (fun _ : S => (1:ℝ≥0∞)) w ∂ζ) = _
    rw [lintegral_indicator hs,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  rw [←hF0,←hF0,retainedLower,lintegral_map hF hRead]
  have hFr : Measurable (fun z : Ω => F (retainedRead t z)) := hF.comp hRead
  rw [lintegral_prod _ hFr.aemeasurable,Measure.lintegral_compProd hF]
  have hK : Measurable (fun y : S => ∫⁻ z, F (retainedRead t (y,z)) ∂Γ) :=
    (hF.comp hRead).lintegral_prod_right'
  rw [Measure.lintegral_compProd hK]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => by
    have hX : Measurable (fun o => F (x,o)) := hF.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, ∫⁻ z, F (retainedRead t ((x,y),z)) ∂Γ ∂κ x) =
      ∫⁻ o, F (x,o) ∂lowerMomentumKernel κ t x
    rw [lowerMomentumKernel_apply,lintegral_map hX hObs]
    exact (lintegral_prod _ (hX.comp hObs).aemeasurable).symm

end
end ColdStartV13.VisitRetainedKernelLaw

open ColdStartV13.VisitRetainedKernelLaw
#print axioms retained_lower_measure_disintegration
