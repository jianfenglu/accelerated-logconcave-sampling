import ColdStartV13.RetainedHeatNoiseScore
import ColdStartV13.ConditionalLawMap
import ColdStartV13.OUProjection
import ColdStartV13.HeatEndpoint

/-! # Relative position Fisher after forgetting retained momentum

On the actual independent Gaussian position observation, the marginal
relative score is the nested conditional projection of the joint relative
score. No differentiation through a possibly rough retained kernel.
-/
namespace ColdStartV13.KineticMarginalFisher
open Filter MeasureTheory ProbabilityTheory
open ColdStartV13.HeatNoiseScore ColdStartV13.RetainedHeatNoiseScore
open ColdStartV13.ConditionalLawMap ColdStartV13.OUProjection
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem marginal_relative_score_energy_le (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {v : ℝ} (hv : 0 < v)
    (hX : Integrable (Prod.snd : A×E→E) (ν ⊗ₘ κ))
    {s : E→E} (hs : StronglyMeasurable s)
    (hL : MemLp (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2 - s (heatObservation v z.2))
      (2:ℝ≥0∞) (ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E)))) :
    let p := (ν ⊗ₘ κ).snd
    let μ := ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E))
    Integrable (fun z : A×(E×E) =>
      ‖logDensityScore p v (heatObservation v z.2)-s (heatObservation v z.2)‖^2) μ ∧
    (∫ z : A×(E×E), ‖logDensityScore p v (heatObservation v z.2)-s (heatObservation v z.2)‖^2 ∂μ) ≤
    ∫ z : A×(E×E), ‖logDensityScore (κ z.1) v (heatObservation v z.2)-s (heatObservation v z.2)‖^2 ∂μ := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E))
  let p := (ν ⊗ₘ κ).snd
  let Y := fun z : A×(E×E) => heatObservation v z.2
  let V := fun z : A×(E×E) => (z.1,Y z)
  let X := fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2
  let R := fun z : A×(E×E) => X z-s (Y z)
  let Y₀ : E×E→E := heatObservation v
  have hY₀ : Measurable Y₀ := by unfold Y₀ heatObservation; fun_prop
  have hY : Measurable Y := hY₀.comp measurable_snd
  have hV : Measurable V := measurable_fst.prodMk hY
  have hν : μ.map Prod.snd = p.prod (stdGaussian E) := by
    apply Measure.ext_of_lintegral
    intro j hj
    have hK (a : A) : (κ ×ₖ Kernel.const A (stdGaussian E)) a = (κ a).prod (stdGaussian E) := by
      rw [Kernel.prod_apply,Kernel.const_apply]
    rw [lintegral_map hj measurable_snd]
    have hx : Measurable (fun z : A×(E×E) => j z.2) := hj.comp measurable_snd
    rw [Measure.lintegral_compProd hx,lintegral_prod _ hj.aemeasurable]
    simp_rw [hK,lintegral_prod _ hj.aemeasurable]
    unfold p Measure.snd
    rw [lintegral_map hj.lintegral_prod_right' measurable_snd]
    exact (Measure.lintegral_compProd (hj.lintegral_prod_right'.comp measurable_snd)).symm
  have hp : Integrable id p := by
    exact (integrable_map_measure continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).2 hX
  have hG : Integrable (fun z : E×E => -(Real.sqrt v)⁻¹ • z.2) (μ.map Prod.snd) := by
    rw [hν]
    exact ((show Integrable (id : E→E) (stdGaussian E) from IsGaussian.integrable_id).smul _).comp_snd p
  have hXμ : Integrable X μ := hG.comp_aemeasurable measurable_snd.aemeasurable
  have h₀ := (gaussian_heat_score_noise p hp hv).symm
  have h₀' : (fun z : E×E => logDensityScore p v (Y₀ z)) =ᵐ[μ.map Prod.snd]
      (μ.map Prod.snd)[fun z : E×E => -(Real.sqrt v)⁻¹ • z.2 |
        (inferInstance : MeasurableSpace E).comap Y₀] := hν.symm ▸ h₀
  have hmarg : μ[X | (inferInstance : MeasurableSpace E).comap Y] =ᵐ[μ]
      fun z => logDensityScore p v (Y z) :=
    (condExp_pullback μ measurable_snd hY₀ hG h₀').symm
  have hjoint : μ[X | (inferInstance : MeasurableSpace (A×E)).comap V] =ᵐ[μ]
      fun z => logDensityScore (κ z.1) v (Y z) := retained_heat_score_noise ν κ hX hv
  have hI : Integrable (fun z => s (Y z)) μ := by
    refine (hXμ.sub (hL.integrable (by norm_num))).congr (Eventually.of_forall fun z => ?_)
    change (X z-(X z-s (Y z))) = s (Y z)
    abel
  let n := (inferInstance : MeasurableSpace E).comap Y
  let m := (inferInstance : MeasurableSpace (A×E)).comap V
  have hnm : n ≤ m := by
    change (inferInstance : MeasurableSpace E).comap Y ≤ (inferInstance : MeasurableSpace (A×E)).comap V
    rw [show Y = Prod.snd ∘ V from rfl,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hnM : StronglyMeasurable[n] (fun z => s (Y z)) :=
    hs.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hmM : StronglyMeasurable[m] (fun z => s (Y z)) := hnM.mono hnm
  have hR_n : μ[R | n] =ᵐ[μ] fun z => logDensityScore p v (Y z)-s (Y z) := by
    have h := condExp_sub hXμ hI n
    rw [condExp_of_stronglyMeasurable hY.comap_le hnM hI] at h
    exact h.trans (hmarg.sub (ae_eq_refl _))
  have hR_m : μ[R | m] =ᵐ[μ] fun z => logDensityScore (κ z.1) v (Y z)-s (Y z) := by
    have h := condExp_sub hXμ hI m
    rw [condExp_of_stronglyMeasurable hV.comap_le hmM hI] at h
    exact h.trans (hjoint.sub (ae_eq_refl _))
  have ht : μ[μ[R | m] | n] =ᵐ[μ] μ[R | n] := condExp_condExp_of_le hnm hV.comap_le
  have hM := memLp_condExp hV.comap_le (show MemLp R 2 μ from hL)
  have hN := memLp_condExp hY.comap_le (show MemLp R 2 μ from hL)
  refine ⟨(hN.integrable_norm_pow' (p:=2)).congr
    (hR_n.mono fun _ h => congrArg (fun x : E => ‖x‖^2) h),?_⟩
  have hD := integral_sq_norm_sub_condExp hY.comap_le hM
  have hPos : 0 ≤ ∫ z, ‖μ[R | m] z-μ[μ[R | m] | n] z‖^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [hD,integral_congr_ae (ht.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h)),
    integral_congr_ae (hR_n.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h)),
    integral_congr_ae (hR_m.mono (fun _ h => congrArg (fun x : E => ‖x‖^2) h))] at hPos
  exact sub_nonneg.mp hPos


/-- Genuine position-only relative Fisher at the intermediate heat stage.
The numerator is the Gaussian heat law of the actual position marginal. -/
theorem marginal_relativeFisher_le (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (q : Measure E) [IsProbabilityMeasure q]
    {v : ℝ} (hv : 0 < v)
    (hX : Integrable (Prod.snd : A×E→E) (ν ⊗ₘ κ))
    (hL : MemLp (fun z : A×(E×E) => -(Real.sqrt v)⁻¹ • z.2.2 -
        logDensityScore q v (heatObservation v z.2))
      (2:ℝ≥0∞) (ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E)))) :
    HeatEndpoint.relativeFisher (ν ⊗ₘ κ).snd q v ≤
      ∫ z : A×(E×E), ‖logDensityScore (κ z.1) v (heatObservation v z.2)-
        logDensityScore q v (heatObservation v z.2)‖^2 ∂(ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E))) := by
  let p := (ν ⊗ₘ κ).snd
  let μ := ν ⊗ₘ (κ ×ₖ Kernel.const A (stdGaussian E))
  let Y := fun z : A×(E×E) => heatObservation v z.2
  let J := fun y => ‖logDensityScore p v y-logDensityScore q v y‖^2
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs (P : Measure E) [IsProbabilityMeasure P] : StronglyMeasurable (logDensityScore P v) := by
    have H := measurable_conditional_logScore (Kernel.const Unit P) hv
    exact H.comp_measurable (measurable_const.prodMk measurable_id :
      Measurable (fun y : E => ((),y)))
  have hJ : StronglyMeasurable J := ((hs p).sub (hs q)).norm.pow 2
  have hY₀ : Measurable (heatObservation (E:=E) v) := by unfold heatObservation; fun_prop
  have hY : Measurable Y := hY₀.comp measurable_snd
  have hYlaw : μ.map Y = HeatTail.heatLaw p v := by
    have hp : μ.map Prod.snd = p.prod (stdGaussian E) := by
      apply Measure.ext_of_lintegral
      intro j hj
      have hK (a : A) : (κ ×ₖ Kernel.const A (stdGaussian E)) a = (κ a).prod (stdGaussian E) := by
        rw [Kernel.prod_apply,Kernel.const_apply]
      rw [lintegral_map hj measurable_snd]
      have hx : Measurable (fun z : A×(E×E) => j z.2) := hj.comp measurable_snd
      rw [Measure.lintegral_compProd hx,lintegral_prod _ hj.aemeasurable]
      simp_rw [hK,lintegral_prod _ hj.aemeasurable]
      unfold p Measure.snd
      rw [lintegral_map hj.lintegral_prod_right' measurable_snd]
      exact (Measure.lintegral_compProd (hj.lintegral_prod_right'.comp measurable_snd)).symm
    change μ.map ((heatObservation v) ∘ Prod.snd) = _
    rw [← Measure.map_map hY₀ measurable_snd,hp]
    rfl
  have hI (x : E) : J x =
      ‖fderiv ℝ (RelativeDeBruijn.logRatio (HeatEquation.density p v) (HeatEquation.density q v)) x‖^2 := by
    obtain ⟨hp,hp'⟩ := HeatEquation.gaussian_density_contDiff_pos p hv
    obtain ⟨hq,hq'⟩ := HeatEquation.gaussian_density_contDiff_pos q hv
    have hLp := ((hp.differentiable (by norm_num) x).hasFDerivAt.log (hp' x).ne').differentiableAt
    have hLq := ((hq.differentiable (by norm_num) x).hasFDerivAt.log (hq' x).ne').differentiableAt
    unfold J RelativeDeBruijn.logRatio
    have hDiff : fderiv ℝ (fun z => Real.log (HeatEquation.density p v z)-
        Real.log (HeatEquation.density q v z)) x =
        fderiv ℝ (fun z => Real.log (HeatEquation.density p v z)) x -
        fderiv ℝ (fun z => Real.log (HeatEquation.density q v z)) x := fderiv_sub hLp hLq
    rw [hDiff,logDensityScore,logDensityScore,← map_sub,LinearIsometryEquiv.norm_map]
  have hF : HeatEndpoint.relativeFisher p q v = ∫ z, J (Y z) ∂μ := by
    unfold HeatEndpoint.relativeFisher
    simp_rw [← hI]
    rw [← hYlaw,integral_map hY.aemeasurable hJ.aestronglyMeasurable]
  rw [hF]
  exact (marginal_relative_score_energy_le ν κ hv hX (hs q) hL).2

end
end ColdStartV13.KineticMarginalFisher

#print axioms ColdStartV13.KineticMarginalFisher.marginal_relative_score_energy_le
#print axioms ColdStartV13.KineticMarginalFisher.marginal_relativeFisher_le
