import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.VisitOUFibrePair

/-! Canonical retained Gaussian posterior pairing. The lower mark here
is the actual conditional OU mean, not an unnamed test function
assumed equal to a conditional expectation. -/
namespace ColdStartV13.VisitRetainedCanonicalMark
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitOUFibrePair ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open scoped ENNReal
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Γ" => (stdGaussian (V I))
local notation "S" => (V I×V I)
local notation "Ω" => S×V I

def retainedMark (κ : Kernel (V I) (V I)) (f : S → ℝ) (t : ℝ) (q : S) : ℝ :=
  ouMark (κ q.1) (fun x => f (q.1,x)) t q.2

set_option maxHeartbeats 270000 in
theorem canonical_retained_pairing (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0 < t) (f g : S → ℝ)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hF : MemLp f 2 (ν ⊗ₘ κ)) (hG : MemLp g 2 (retainedLower (ν ⊗ₘ κ) t))
    (hC : MemLp (retainedMark κ f t) 2 (retainedLower (ν ⊗ₘ κ) t)) :
    (∫ q, retainedMark κ f t q*g q ∂retainedLower (ν ⊗ₘ κ) t) =
      ∫ q : Ω, f q.1*g (retainedRead t q) ∂(ν ⊗ₘ κ).prod Γ := by
  let μ := ν ⊗ₘ κ
  let νlow := retainedLower μ t
  let C := retainedMark κ f t
  let κlo := lowerMomentumKernel κ t
  have hRead : Measurable (retainedRead (I:=I) t) := retainedRead_fixed_measurable t
  have hObs : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  have hL (x : V I) : κlo x = ((κ x).prod Γ).map (observedPair t) :=
    lowerMomentumKernel_apply κ t x
  have : IsMarkovKernel κlo := ⟨fun x => hL x ▸
    (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance⟩
  have hMap : νlow = ν ⊗ₘ κlo := retained_lower_measure_disintegration ν κ t
  have hB : MemLp (fun q : Ω => g (retainedRead t q)) 2 (μ.prod Γ) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hRead.aemeasurable).mp hG
  have hPi : Integrable (fun q : Ω => f q.1*g (retainedRead t q)) (μ.prod Γ) :=
    (hF.comp_fst Γ).integrable_mul hB
  have hPL : Integrable (fun q : S => C q*g q) (ν ⊗ₘ κlo) :=
    hMap ▸ hC.integrable_mul hG
  have hFx : ∀ᵐ x ∂ν, MemLp (fun y => f (x,y)) 2 (κ x) := by
    have hI := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
    filter_upwards [(Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI |>.1] with x hx
    exact (memLp_two_iff_integrable_sq (hf.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  have hGx : ∀ᵐ x ∂ν, MemLp (fun y => g (x,y)) 2 (κlo x) := by
    have hI : Integrable (fun y => (g y)^2) (ν ⊗ₘ κlo) :=
      hMap ▸ (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
    filter_upwards [(Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI |>.1] with x hx
    exact (memLp_two_iff_integrable_sq (hg.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx
  change (∫ q, C q*g q ∂νlow) = _
  rw [hMap,Measure.integral_compProd hPL,integral_prod _ hPi,Measure.integral_compProd hPi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hFx,hGx] with x hFx' hGx'
  rw [hL x] at hGx' ⊢
  have hh := true_ou_fibre_pair (κ x) ht (fun y => f (x,y)) (fun y => g (x,y))
    (hf.comp_measurable (measurable_const.prodMk measurable_id))
    (hg.comp_measurable (measurable_const.prodMk measurable_id)) hFx' hGx'
  simp_rw [←integral_const_mul] at hh
  exact hh

/-- The canonical Markov-fibre OU mark is the conditional expectation
given the entire retained-position/lower-momentum observation. -/
theorem canonical_retained_conditional_expectation
    (ν : Measure (V I)) [IsProbabilityMeasure ν]
    (κ : Kernel (V I) (V I)) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0 < t) (f : S → ℝ)
    (hf : StronglyMeasurable f) (hF : MemLp f 2 (ν ⊗ₘ κ))
    (hCm : StronglyMeasurable (retainedMark κ f t))
    (hC : MemLp (retainedMark κ f t) 2 (retainedLower (ν ⊗ₘ κ) t)) :
    let μ := ν ⊗ₘ κ
    let Y := retainedRead t
    (μ.prod Γ)[fun z : Ω => f z.1 | (inferInstance : MeasurableSpace S).comap Y] =ᵐ[μ.prod Γ]
      fun z => retainedMark κ f t (Y z) := by
  let μ := ν ⊗ₘ κ
  let P := μ.prod Γ
  let Y := retainedRead (I:=I) t
  let C := retainedMark κ f t
  have hY : Measurable Y := retainedRead_fixed_measurable t
  have hm : (inferInstance : MeasurableSpace S).comap Y ≤ Prod.instMeasurableSpace := hY.comap_le
  have hAi : Integrable (fun z : Ω => f z.1) P := (hF.comp_fst Γ).integrable (by norm_num)
  have hCl : MemLp (fun z => C (Y z)) 2 P :=
    (memLp_map_measure_iff hCm.aestronglyMeasurable hY.aemeasurable).mp hC
  have hCi := hCl.integrable (by norm_num)
  have hCSm : AEStronglyMeasurable[(inferInstance : MeasurableSpace S).comap Y] (fun z => C (Y z)) P :=
    (hCm.measurable.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hAi (fun _ _ _ => hCi.integrableOn) ?_ hCSm
  intro B hB _
  rcases MeasurableSpace.measurableSet_comap.mp hB with ⟨B₀,h₀,rfl⟩
  let g := B₀.indicator (fun _ : S => (1:ℝ))
  have hg : StronglyMeasurable g := stronglyMeasurable_const.indicator h₀
  let : IsProbabilityMeasure (retainedLower μ t) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hg₀ : MemLp g 2 (retainedLower μ t) := memLp_indicator_const 2 h₀ 1 (Or.inr (measure_ne_top _ _))
  have hEq := canonical_retained_pairing ν κ ht f g hf hg hF hg₀ hC
  change (∫ q, C q*g q ∂P.map Y) = _ at hEq
  have hCG : AEStronglyMeasurable (fun q => C q*g q) (P.map Y) :=
    (hCm.mul hg).aestronglyMeasurable
  rw [integral_map hY.aemeasurable hCG] at hEq
  have hL : (fun q => C (Y q)*g (Y q)) = (Y ⁻¹' B₀).indicator (fun q => C (Y q)) := by
    funext q
    by_cases h : Y q ∈ B₀ <;> simp [g,h]
  have hR : (fun q : Ω => f q.1*g (Y q)) = (Y ⁻¹' B₀).indicator (fun q : Ω => f q.1) := by
    funext q
    by_cases h : Y q ∈ B₀ <;> simp [g,h]
  change (∫ q in Y ⁻¹' B₀, C (Y q) ∂P) = ∫ q in Y ⁻¹' B₀, f q.1 ∂P
  rw [←integral_indicator (hY h₀),←integral_indicator (hY h₀),←hL,←hR]
  exact hEq

end
end ColdStartV13.VisitRetainedCanonicalMark

open ColdStartV13.VisitRetainedCanonicalMark
#print axioms canonical_retained_pairing

#print axioms canonical_retained_conditional_expectation
