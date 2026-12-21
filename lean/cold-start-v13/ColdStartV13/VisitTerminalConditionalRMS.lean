import ColdStartV13.OUProjection
import Mathlib.MeasureTheory.Integral.Prod
namespace ColdStartV13.VisitTerminalConditionalRMS
open MeasureTheory Set
noncomputable section
variable {A B H S E : Type*} [mA : MeasurableSpace A] [mB : MeasurableSpace B] [MeasurableSpace H]
 [mS : MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Filling an upper read with independent noise: the true conditional expectation of any raw
mark given the resulting read equals that of its upper projection. No Markov premise. -/
theorem projection (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure H) [IsProbabilityMeasure ν]
    (T : A→B) (R : B×H→S) (hT : Measurable T) (hR : Measurable R) (F : A→E) (hF : Integrable F μ) :
    let Q := fun z : A×H => R (T z.1,z.2)
    let M := mS.comap Q
    let P := μ[F | mB.comap T]
    (μ.prod ν)[fun z=>F z.1 | M] =ᵐ[μ.prod ν] (μ.prod ν)[fun z=>P z.1 | M] := by
  intro Q M P
  have hQ : Measurable[Prod.instMeasurableSpace] Q := hR.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  have hM : M ≤ Prod.instMeasurableSpace := hQ.comap_le
  have hF' := hF.comp_fst ν
  have hP : Integrable P μ := integrable_condExp
  have hP' := hP.comp_fst ν
  apply ae_eq_condExp_of_forall_setIntegral_eq hM hP' (fun _ _ _=>integrable_condExp.integrableOn) _
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_condExp hM hF' hs]
  obtain ⟨t,ht,rfl⟩ := hs
  have hst : MeasurableSet[Prod.instMeasurableSpace] (Q ⁻¹' t) := hQ ht
  rw [←integral_indicator hst,←integral_indicator hst,
    integral_prod_symm _ (hF'.indicator hst),integral_prod_symm _ (hP'.indicator hst)]
  apply integral_congr_ae
  filter_upwards with v
  let Z := fun a:A=> R (T a,v)
  have hZ : Measurable[mB.comap T] Z :=
    hR.comp ((show Measurable[mB.comap T] T from measurable_iff_comap_le.2 le_rfl).prodMk measurable_const)
  have hz : MeasurableSet (Z ⁻¹' t) := (hT.comap_le _ (hZ ht))
  change (∫a, (Z ⁻¹' t).indicator F a ∂μ) = ∫a, (Z ⁻¹' t).indicator P a ∂μ
  rw [integral_indicator hz,integral_indicator hz]
  exact (setIntegral_condExp hT.comap_le hF (hZ ht)).symm
/-- Strong one-row data processing in RMS, measured on the richer observation and not the raw mark. -/
theorem rms (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure H) [IsProbabilityMeasure ν]
    (T : A→B) (R : B×H→S) (hT : Measurable T) (hR : Measurable R) (F : A→E) (hF : MemLp F 2 μ) :
    let M := mS.comap (fun z : A×H=>R (T z.1,z.2))
    let P := μ[F | mB.comap T]
    (∫ z, ‖(μ.prod ν)[fun z=>F z.1 | M] z‖^2 ∂μ.prod ν) ≤ ∫ a,‖P a‖^2 ∂μ := by
  intro M P
  have HP : MemLp P 2 μ := OUProjection.memLp_condExp hT.comap_le hF
  have hPf : MemLp (fun z : A×H=>P z.1) 2 (μ.prod ν) :=
    HP.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst
  have hM : M ≤ Prod.instMeasurableSpace := (hR.comp ((hT.comp measurable_fst).prodMk measurable_snd)).comap_le
  have hcon := projection μ ν T R hT hR F (hF.integrable (by norm_num))
  dsimp only at hcon
  have hEq : (∫ z, ‖(μ.prod ν)[fun z=>F z.1 | M] z‖^2 ∂μ.prod ν) = ∫ z, ‖(μ.prod ν)[fun z=>P z.1 | M] z‖^2 ∂μ.prod ν :=
    integral_congr_ae (hcon.mono (fun _ h=>congrArg (fun v:E=>‖v‖^2) h))
  rw [hEq]
  have hPyth := OUProjection.integral_sq_norm_sub_condExp hM hPf
  have hpos : 0≤∫ z, ‖P z.1-(μ.prod ν)[fun z=>P z.1 | M] z‖^2 ∂μ.prod ν :=
    integral_nonneg (fun _=>sq_nonneg _)
  rw [hPyth] at hpos
  have he := integral_fun_fst (μ:=μ) (ν:=ν) (fun a:A=>‖P a‖^2)
  rw [probReal_univ,one_smul] at he
  exact (sub_nonneg.mp hpos).trans_eq he
end
end ColdStartV13.VisitTerminalConditionalRMS
#print axioms ColdStartV13.VisitTerminalConditionalRMS.projection
#print axioms ColdStartV13.VisitTerminalConditionalRMS.rms
