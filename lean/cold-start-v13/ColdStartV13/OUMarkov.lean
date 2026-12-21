import ColdStartV13.OUProjection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Independent-noise Markov property for the OU mark

Source: `cold-start-local-v13.tex`, §2, lines 263–278. Independent noise is
realized on a separate factor with the product law.
-/

open MeasureTheory
open scoped MeasureTheory

namespace ColdStartV13.OUMarkov

variable {Ω N E : Type*} [mΩ : MeasurableSpace Ω] [mN : MeasurableSpace N]
  {μ : Measure Ω} {ν : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [CompleteSpace E]

section General

variable [NormedSpace ℝ E]

/-- Adding independent noise to the conditioning information does not change
the conditional expectation of a signal on the base space. -/
theorem condExp_prod_fst {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → E}
    (hf : Integrable f μ) :
    (@Measure.prod Ω N mΩ mN μ ν)[f ∘ (Prod.fst : Ω × N → Ω) | m.prod mN] =ᵐ[@Measure.prod Ω N mΩ mN μ ν]
      (μ[f | m]) ∘ Prod.fst := by
  let : MeasurableSpace Ω := mΩ
  have hp : m.prod mN ≤ mΩ.prod mN :=
    sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  let g := μ[f | m]
  have hg : Integrable g μ := integrable_condExp
  have hgM : StronglyMeasurable[m.prod mN] (g ∘ (Prod.fst : Ω × N → Ω)) :=
    (stronglyMeasurable_condExp (μ := μ) (m := m) (f := f)).comp_measurable
      (@measurable_fst Ω N m mN)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hp (hf.comp_fst ν)
      (fun _ _ _ => (hg.comp_fst ν).integrableOn) ?_ hgM.aestronglyMeasurable).symm
  intro s hs _
  have hs₀ : MeasurableSet s := hp s hs
  have hg₁ := (hg.comp_fst ν).indicator hs₀
  have hf₁ := (hf.comp_fst ν).indicator hs₀
  rw [← integral_indicator hs₀, ← integral_indicator hs₀,
    integral_prod_symm _ hg₁, integral_prod_symm _ hf₁]
  apply integral_congr_ae
  filter_upwards [] with z
  let sz : Set Ω := (fun x => (x, z)) ⁻¹' s
  have hsz : MeasurableSet[m] sz :=
    (measurable_id.prodMk measurable_const : @Measurable Ω (Ω × N) m (m.prod mN)
      (fun x => (x, z))) hs
  have hsz₀ : MeasurableSet sz := hm _ hsz
  change (∫ x, sz.indicator g x ∂μ) = ∫ x, sz.indicator f x ∂μ
  rw [integral_indicator hsz₀, integral_indicator hsz₀]
  exact setIntegral_condExp hm hf hsz

/-- The corresponding assertion for any conditioning information between the
base observation and the base observation together with all independent noise. -/
theorem condExp_between_fst_and_noise {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {k : MeasurableSpace (Ω × N)}
    (hlo : m.comap (Prod.fst : Ω × N → Ω) ≤ k)
    (hhi : k ≤ m.prod mN) {f : Ω → E} (hf : Integrable f μ) :
    (@Measure.prod Ω N mΩ mN μ ν)[f ∘ (Prod.fst : Ω × N → Ω) | k]
      =ᵐ[@Measure.prod Ω N mΩ mN μ ν] μ[f | m] ∘ Prod.fst := by
  let : MeasurableSpace Ω := mΩ
  have hp : m.prod mN ≤ mΩ.prod mN :=
    sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hfst : @Measurable (Ω × N) Ω k m Prod.fst := measurable_iff_comap_le.mpr hlo
  have hgM : StronglyMeasurable[k] (μ[f | m] ∘ (Prod.fst : Ω × N → Ω)) :=
    (stronglyMeasurable_condExp (μ := μ) (m := m) (f := f)).comp_measurable hfst
  refine (condExp_condExp_of_le (μ := μ.prod ν) (f := f ∘ Prod.fst) hhi hp).symm.trans ?_
  refine (condExp_congr_ae (m := k) (condExp_prod_fst (ν := ν) hm hf)).trans ?_
  rw [condExp_of_stronglyMeasurable (hhi.trans hp) hgM (integrable_condExp.comp_fst ν)]

variable {S T : Type*} [mS : MeasurableSpace S] [mT : MeasurableSpace T]

/-- On the product probability space, the later observation `step (Y, noise)`
adds no information about the base mark once `Y` is known. This proves the
Markov sufficiency hypothesis of the discrete L² argument. In the special case
`step (y, z) = a • y + b • z`, independent Gaussian noise gives the OU step.
The law of the noise is arbitrary here. Retained data can be part of `Y`. -/
theorem markov_sufficiency_prod {Y : Ω → S} (hY : Measurable Y)
    {step : S × N → T} (hstep : Measurable step) {f : Ω → E} (hf : Integrable f μ) :
    let early : MeasurableSpace (Ω × N) := mS.comap (Y ∘ Prod.fst)
    let late : MeasurableSpace (Ω × N) := mT.comap (fun w => step (Y w.1, w.2))
    (@Measure.prod Ω N mΩ mN μ ν)[f ∘ (Prod.fst : Ω × N → Ω) | early ⊔ late]
      =ᵐ[@Measure.prod Ω N mΩ mN μ ν]
        (@Measure.prod Ω N mΩ mN μ ν)[f ∘ (Prod.fst : Ω × N → Ω) | early] := by
  let m := mS.comap Y
  let early := mS.comap (Y ∘ (Prod.fst : Ω × N → Ω))
  let late := mT.comap (fun w : Ω × N => step (Y w.1, w.2))
  change (@Measure.prod Ω N mΩ mN μ ν)[f ∘ Prod.fst | early ⊔ late]
    =ᵐ[@Measure.prod Ω N mΩ mN μ ν] (@Measure.prod Ω N mΩ mN μ ν)[f ∘ Prod.fst | early]
  have heq : m.comap (Prod.fst : Ω × N → Ω) = early :=
    MeasurableSpace.comap_comp
  have he : early ≤ m.prod mN := heq ▸ le_sup_left
  have hYm : @Measurable Ω S m mS Y := measurable_iff_comap_le.mpr rfl.le
  have hl : late ≤ m.prod mN :=
    (hstep.comp ((hYm.comp (@measurable_fst Ω N m mN)).prodMk
      (@measurable_snd Ω N m mN))).comap_le
  let : MeasurableSpace Ω := mΩ
  exact (condExp_between_fst_and_noise (ν := ν) hY.comap_le (heq.le.trans le_sup_left)
    (sup_le he hl) hf).trans (condExp_between_fst_and_noise (ν := ν) hY.comap_le heq.le he hf).symm

end General

section OU

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The update in (ou), with the noise represented by the second coordinate. -/
noncomputable def ouStep (h : ℝ) (w : H × H) : H :=
  Real.exp (-h) • w.1 + Real.sqrt (1 - Real.exp (-(2 * h))) • w.2

theorem measurable_ouStep (h : ℝ) : Measurable (ouStep (H := H) h) :=
  ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)).measurable

/-- The squared-increment identity for the affine OU update on the product
probability space. Since Markov sufficiency uses only independence, the
statement applies to arbitrary noise laws, in particular an independent
standard Gaussian. The differential estimate still requires a Gaussian noise
law, regularity of the posterior mean, and a justified limit. -/
theorem ou_squared_increment {νH : Measure H} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure νH] [InnerProductSpace ℝ E] {Y : Ω → H} (hY : Measurable Y)
    (h : ℝ) {f : Ω → E} (hf : MemLp f 2 μ) :
    let early := (inferInstance : MeasurableSpace H).comap (Y ∘ Prod.fst)
    let late := (inferInstance : MeasurableSpace H).comap
      (fun w : Ω × H => ouStep h (Y w.1, w.2))
    (∫ w, ‖(μ.prod νH)[f ∘ Prod.fst | early] w - (μ.prod νH)[f ∘ Prod.fst | late] w‖ ^ 2
        ∂(μ.prod νH)) =
      (∫ w, ‖(μ.prod νH)[f ∘ Prod.fst | early] w‖ ^ 2 ∂(μ.prod νH)) -
        ∫ w, ‖(μ.prod νH)[f ∘ Prod.fst | late] w‖ ^ 2 ∂(μ.prod νH) := by
  dsimp only
  exact OUProjection.markov_squared_increment
    (hY.comp measurable_fst).comap_le
    ((measurable_ouStep h).comp ((hY.comp measurable_fst).prodMk measurable_snd)).comap_le
    (hf.comp_fst νH)
    (markov_sufficiency_prod hY (measurable_ouStep h)
      (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two)))

end OU

end ColdStartV13.OUMarkov
