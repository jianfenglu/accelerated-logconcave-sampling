import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Glue genuine conditional expectations in arbitrary retained-data fibres. -/
namespace ColdStartV13.ConditionalFibres
open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {A B Ω F : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Conditional expectations in the retained-data fibres identify the
global conditional expectation given retained data and observation. -/
theorem conditional_of_fibres (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A Ω) [IsMarkovKernel κ] {Y : Ω→B} (hY : Measurable Y)
    {f : A×Ω → F} {g : A×B → F}
    (hF : Integrable f (ν ⊗ₘ κ)) (hG : StronglyMeasurable g)
    (hFib : ∀ᵐ a ∂ν, (fun z => g (a,Y z)) =ᵐ[κ a]
      (κ a)[fun z => f (a,z) | (inferInstance : MeasurableSpace B).comap Y]) :
    let Z := fun z : A×Ω => (z.1,Y z.2)
    let μ := ν ⊗ₘ κ
    (fun z => g (Z z)) =ᵐ[μ] μ[f | (inferInstance : MeasurableSpace (A×B)).comap Z] := by
  dsimp only
  let Z := fun z : A×Ω => (z.1,Y z.2)
  let μ := ν ⊗ₘ κ
  have hZM : Measurable Z := measurable_fst.prodMk (hY.comp measurable_snd)
  have hGZ : StronglyMeasurable (g ∘ Z) := hG.comp_measurable hZM
  have hFInt := (Measure.integrable_compProd_iff hF.aestronglyMeasurable).1 hF
  have hGZInt : Integrable (g ∘ Z) μ := by
    apply (Measure.integrable_compProd_iff hGZ.aestronglyMeasurable).2
    constructor
    · exact hFib.mono (fun _ ha => integrable_condExp.congr ha.symm)
    · apply hFInt.2.mono'
      · have h1 : StronglyMeasurable (fun z : A×Ω => ‖g (Z z)‖) := hGZ.norm
        exact h1.integral_kernel_prod_right'.aestronglyMeasurable
      · filter_upwards [hFib] with a ha
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have hEq : (∫ z, ‖g (Z (a,z))‖ ∂(κ a)) =
            ∫ z, ‖(κ a)[fun z => f (a,z) | (inferInstance : MeasurableSpace B).comap Y] z‖ ∂(κ a) :=
          integral_congr_ae (ha.mono fun _ h => congrArg norm h)
        change (∫ z, ‖g (Z (a,z))‖ ∂(κ a)) ≤ _
        rw [hEq]
        exact integral_norm_condExp_le _
  have hMe : AEStronglyMeasurable[(inferInstance : MeasurableSpace (A×B)).comap Z] (g ∘ Z) μ :=
    (hG.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        @Measurable _ _ ((inferInstance : MeasurableSpace (A×B)).comap Z) _ Z)).aestronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hZM.comap_le hF
    (fun _ _ _ => hGZInt.integrableOn) ?_ hMe
  intro s hs _
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨t,ht,rfl⟩
  have hSt : MeasurableSet (Z ⁻¹' t) := hZM ht
  change (∫ x in Z ⁻¹' t, (g ∘ Z) x ∂μ) = ∫ x in Z ⁻¹' t, f x ∂μ
  rw [← integral_indicator hSt,← integral_indicator hSt,Measure.integral_compProd
    (hGZInt.indicator hSt),Measure.integral_compProd (hF.indicator hSt)]
  apply integral_congr_ae
  filter_upwards [hFib,hFInt.1] with a hg ha
  let u := (fun y : B => (a,y)) ⁻¹' t
  have hu : MeasurableSet u := (measurable_const.prodMk measurable_id) ht
  have hM : MeasurableSet[(inferInstance : MeasurableSpace B).comap Y] (Y ⁻¹' u) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨u,hu,rfl⟩
  have hU : MeasurableSet (Y ⁻¹' u) := hY hu
  have hL (j : A×Ω→F) :
      (fun z => (Z ⁻¹' t).indicator j (a,z)) =
        (Y ⁻¹' u).indicator (fun z => j (a,z)) := by
    funext z
    rfl
  rw [hL,hL,integral_indicator hU,integral_indicator hU]
  exact (setIntegral_congr_ae hU (hg.mono (fun _ hh _ => hh))).trans
    (setIntegral_condExp (μ:=κ a) hY.comap_le ha hM)

end
end ColdStartV13.ConditionalFibres
