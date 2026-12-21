import ColdStartV13.VisitMomentumSemigroup
import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.VisitMomentumClock
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitHardProjectedFubini
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => X×(X×X)
local notation "Γ" => stdGaussian X

set_option maxHeartbeats 590000 in
/-- Exact bridge from the projected Gaussian tape budget to the conditional
lower observed law used in the noncompact form. No equality or
integrability of physical price integrals is assumed. -/
theorem prices_to_observed_fibres
    (ν : Measure X) [IsProbabilityMeasure ν] (κhi : Kernel X X)
    [IsMarkovKernel κhi] {c a v : ℝ}
    (ρ : ℝ → X → Measure X)
    (hLo : ∀ p ∈ Set.Icc a (a+1), ∀ x, ρ p x = ((κhi x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (P : ℝ×S → ℝ) (hPm : Measurable P) (hP : ∀ q, 0 ≤ P q) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let η := κhi.prod (Kernel.const X Γ)
    let μ := ν ⊗ₘ η
    let t := ouPrecisionClock c v
    let H := fun (s : ℝ×Ω) => P (s.1,(s.2.1,observedPair (t s.1) s.2.2))
    let G := fun (s : ℝ×X) => ∫ o, P (s.1,(s.2,o)) ∂ρ s.1 s.2
    Integrable H (ζ.prod μ) → Integrable G (ζ.prod ν) ∧
      (∫ s, G s ∂ζ.prod ν) = ∫ s, H s ∂ζ.prod μ := by
  intro ζ η μ t H G hI
  let raw := fun (p : ℝ) (x : X) (z : X×X) => P (p,(x,observedPair (t p) z))
  let E := fun (s : ℝ×X) => ∫ z, raw s.1 s.2 z ∂η s.2
  let η' : Kernel (ℝ×X) (X×X) := η.comap (Prod.snd : ℝ×X → X) measurable_snd
  have hM : Measurable (fun q : (ℝ×X)×(X×X) => raw q.1.1 q.1.2 q.2) := by
    have ht : Measurable t := by
      unfold t ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    apply hPm.comp
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ?_)
    unfold observedPair OUIntegratedMark.clock
    fun_prop
  have hE : StronglyMeasurable E :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=η') (f:=fun s z => raw s.1 s.2 z) hM.stronglyMeasurable
  have hE₀ (s : ℝ×X) : 0≤E s := integral_nonneg fun z => hP _
  have hIF : ∀ᵐ p ∂ζ, Integrable (fun x => E (p,x)) ν ∧
      (∫ x, E (p,x) ∂ν)=∫ q, H (p,q) ∂μ := by
    filter_upwards [hI.prod_right_ae] with p hp
    exact ⟨hp.integral_compProd,(Measure.integral_compProd hp).symm⟩
  have hER : Integrable E (ζ.prod ν) := by
    apply (integrable_prod_iff hE.aestronglyMeasurable).2
    refine ⟨hIF.mono fun _ hp => hp.1,?_⟩
    apply hI.integral_prod_left.congr
    filter_upwards [hIF] with p hp
    simp only [Real.norm_of_nonneg (hE₀ _)]
    exact hp.2.symm
  have heq : E =ᵐ[ζ.prod ν] G := by
    have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Set.Icc a (a+1) :=
      (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hin] with s hs
    have hm : Measurable (fun o => P (s.1,(s.2,o))) :=
      hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have ho : Measurable (observedPair (E:=X) (t s.1)) := by unfold observedPair; fun_prop
    dsimp only [E,G,η]
    rw [Kernel.prod_apply,Kernel.const_apply,hLo _ hs s.2,integral_map ho.aemeasurable hm.aestronglyMeasurable]
  refine ⟨hER.congr heq,?_⟩
  rw [←integral_congr_ae heq,integral_prod _ hER,integral_prod _ hI]
  exact integral_congr_ae (hIF.mono fun _ hp => hp.2)

end
end ColdStartV13.VisitHardProjectedFubini
#print axioms ColdStartV13.VisitHardProjectedFubini.prices_to_observed_fibres
