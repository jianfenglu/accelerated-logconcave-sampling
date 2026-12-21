import ColdStartV13.VisitOUObservationFullSupport
import ColdStartV13.ConditionalFibres
import ColdStartV13.VisitExactShiftedDerivativePrice

namespace ColdStartV13.VisitExactOUProjectionDerivative
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.HeatMarkCoupling ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.ConditionalFibres ColdStartV13.VisitOUObservationFullSupport
open ColdStartV13.VisitKernelOUScoreMeasurability ColdStartV13.VisitExactShiftedDerivativePrice
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.GaussianHilbertSchmidt
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section

variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem physical_ou_condExp (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) {f : E → F} (hfM : StronglyMeasurable f) (hf : Integrable f p) :
    (p.prod (stdGaussian E))[fun z : E×E => f z.1 |
      (inferInstance : MeasurableSpace E).comap (observedPair t)] =ᵐ[p.prod (stdGaussian E)]
      fun z => ouMark p f t (observedPair t z) := by
  let Y := fun z : E×E => z.1 + √(clock t) • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  have hMap : (p.prod (stdGaussian E)).map (fun z => (Y z,z.1)) =
      ColdStartV13.GaussianPosterior.observationJoint p (√(clock t)) := rfl
  have ht' := clock_pos ht
  have he := condExp_eq_posterior_of_joint (p.prod (stdGaussian E)) p
    measurable_fst hY (Real.sqrt_pos.mpr ht') hMap hfM hf
  have hInv (z : E×E) : Real.exp t • observedPair t z = Y z := by
    rw [observedPair,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  have hC : (inferInstance : MeasurableSpace E).comap (observedPair (E:=E) t) =
      (inferInstance : MeasurableSpace E).comap Y := by
    apply le_antisymm
    · change (inferInstance : MeasurableSpace E).comap
        ((fun z : E => Real.exp (-t) • z) ∘ Y) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable (fun z : E => Real.exp (-t) • z)).comap_le
    · have hComp : Y = (fun z : E => Real.exp t • z) ∘ observedPair t := by
        funext z
        change Y z = Real.exp t • observedPair t z
        exact (hInv z).symm
      rw [hComp,← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable (fun z : E => Real.exp t • z)).comap_le
  rw [hC]
  refine he.trans (Filter.Eventually.of_forall fun z => ?_)
  change (∫ x, f x ∂ColdStartV13.GaussianConvolution.posterior p (√(clock t)) (Y z)) =
    ∫ x, f x ∂ColdStartV13.GaussianConvolution.posterior p (√(clock t))
      (Real.exp t • observedPair t z)
  rw [hInv]

set_option maxHeartbeats 600000 in
/-- Canonical joint OU conditional expectation on the actual lower
realization with retained first coordinate, not a conditional premise. -/
theorem retained_physical_ou_condExp
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0<t) {f : A×E → F} (hfM : StronglyMeasurable f)
    (hf : Integrable f (ν ⊗ₘ κ)) :
    let η := κ.prod (Kernel.const A (stdGaussian E))
    let μ := ν ⊗ₘ η
    let Z := fun z : A×(E×E) => (z.1,observedPair t z.2)
    μ[fun z : A×(E×E) => f (z.1,z.2.1) |
      (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ]
      fun z => ouMark (κ z.1) (fun y => f (z.1,y)) t (observedPair t z.2) := by
  intro η μ Z
  let F₀ := fun z : A×(E×E) => f (z.1,z.2.1)
  let g := fun z : A×E => ouMark (κ z.1) (fun y => f (z.1,y)) t z.2
  have hG : StronglyMeasurable g :=
    ((kernel_ouMark_measurable κ f hfM).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  have hF₀m : StronglyMeasurable F₀ :=
    hfM.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hfi := (Measure.integrable_compProd_iff hf.aestronglyMeasurable).1 hf
  have hF : Integrable F₀ μ := by
    apply (Measure.integrable_compProd_iff hF₀m.aestronglyMeasurable).2
    constructor
    · filter_upwards [hfi.1] with x hx
      change Integrable (fun y : E×E => f (x,y.1)) (η x)
      rw [show η x = (κ x).prod (stdGaussian E) by
        unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
      exact hx.comp_fst (stdGaussian E)
    · change Integrable (fun x => ∫ z, ‖f (x,z.1)‖ ∂η x) ν
      apply hfi.2.congr
      filter_upwards [hfi.1] with x hx
      rw [show η x = (κ x).prod (stdGaussian E) by
        unfold η; rw [Kernel.prod_apply,Kernel.const_apply], integral_prod _ (hx.norm.comp_fst _)]
      simp [probReal_univ]
  have hFib : ∀ᵐ x ∂ν, (fun z => g (x,observedPair t z)) =ᵐ[η x]
      (η x)[fun z : E×E => F₀ (x,z) |
        (inferInstance : MeasurableSpace E).comap (observedPair t)] := by
    filter_upwards [hfi.1] with x hx
    rw [show η x = (κ x).prod (stdGaussian E) by
      unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
    exact (physical_ou_condExp (κ x) ht
      (hfM.comp_measurable (measurable_const.prodMk measurable_id)) hx).symm
  exact (conditional_of_fibres ν η hO hF hG hFib).symm

theorem physical_projected_derivative_identification
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0<t) {f g : A×E → F} (hfM : StronglyMeasurable f)
    (hf : Integrable f (ν ⊗ₘ κ))
    (hg : ∀ᵐ x ∂ν, Continuous (fun y => g (x,y)))
    (hp :
      let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
      let Z := fun z : A×(E×E) => (z.1, observedPair t z.2)
      μ[fun z : A×(E×E) => f (z.1,z.2.1) |
        (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ] fun z => g (Z z)) :
    ∀ᵐ x ∂ν, (fun y => g (x,y)) = ouMark (κ x) (fun y => f (x,y)) t ∧
      fderiv ℝ (fun y => g (x,y)) = fderiv ℝ (ouMark (κ x) (fun y => f (x,y)) t) := by
  have hce := (hp.symm.trans (retained_physical_ou_condExp ν κ ht hfM hf))
  have hFib := Measure.ae_ae_of_ae_compProd hce
  have hI := ((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  filter_upwards [hg,hFib,hI] with x hx hfx hi
  have hC : Continuous (ouMark (κ x) (fun y => f (x,y)) t) :=
    continuous_iff_continuousAt.mpr fun o =>
      (ouMark_differentiable_all (κ x) hi t o).continuousAt
  rw [Kernel.prod_apply,Kernel.const_apply] at hfx
  have hset : MeasurableSet {y | g (x,y) = ouMark (κ x) (fun y => f (x,y)) t y} :=
    measurableSet_eq_fun hx.measurable hC.measurable
  have hfx' : (fun y => g (x,y)) =ᵐ[((κ x).prod (stdGaussian E)).map (observedPair t)]
      ouMark (κ x) (fun y => f (x,y)) t := (ae_map_iff hO.aemeasurable hset).2 hfx
  exact exact_projected_mark_derivative (κ x) ht hi hx hfx'

/-- Appendix B's literal shifted derivative energy for any actual projected
smooth mark. Projection is stated on the real chronological common source;
there is no additional derivative envelope or coordinatewise bound. -/
theorem actual_projected_window_price
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → F) (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    {c a b v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hb : a≤b) (hbv : b<v)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχ01 : ∀ p,0≤χ p ∧ χ p≤1)
    (g : ℝ → A×E → F)
    (hg : ∀ᵐ p ∂volume.restrict (Set.Icc a b), ∀ᵐ x ∂ν, Continuous (fun y => g p (x,y)))
    (hProj : ∀ᵐ p ∂volume.restrict (Set.Icc a b),
      let μ := ν ⊗ₘ κ.prod (Kernel.const A (stdGaussian E))
      let Z := fun z : A×(E×E) => (z.1,observedPair (ouPrecisionClock c v p) z.2)
      μ[fun z : A×(E×E) => f (z.1,z.2.1) |
        (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ] fun z => g p (Z z)) :
    let H := fun p : ℝ => ∫⁻ x, ∫⁻ z : E×E, ENNReal.ofReal
      (2*hsSq (fderiv ℝ (fun y => g p (x,y)) (observedPair (ouPrecisionClock c v p) z)))
      ∂((κ x).prod (stdGaussian E)) ∂ν
    (∫ p in Set.Icc a b, χ p*((H p).toReal/2)) ≤
      4*v^2*(∫ q, ‖f q‖^2 ∂(ν ⊗ₘ κ)) := by
  intro H
  have hTime : ∀ᵐ p ∂volume.restrict (Set.Icc a b), 0 < ouPrecisionClock c v p :=
    (ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc a b))).mono
      fun p hp => clock_image_positive hc₀ hc₁ ha hb hbv ⟨p,hp,rfl⟩
  have he : H =ᵐ[volume.restrict (Set.Icc a b)] sourceEnergy ν κ f c v := by
    filter_upwards [hg,hTime,hProj] with p hgp htp hpp
    have h := physical_projected_derivative_identification ν κ htp hfM (hf.integrable (by norm_num)) hgp hpp
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    rw [hx.2]
    rfl
  calc
    _ = ∫ p in Set.Icc a b, χ p*((sourceEnergy ν κ f c v p).toReal/2) :=
      integral_congr_ae (he.mono fun _ hp => by rw [hp])
    _ ≤ _ := actual_selected_source_derivative_price ν κ f hfM hf hc₀ hc₁ ha hb hbv χ hχ hχ01

end
end ColdStartV13.VisitExactOUProjectionDerivative
