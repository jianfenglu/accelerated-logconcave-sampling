import ColdStartV13.VisitRetainedPositionProjection
import ColdStartV13.VisitPositionSufficientChart

/-! Pullback of the exact normalized position mark to an actual source
Gaussian array with its sufficient moving-column observable. -/
namespace ColdStartV13.VisitPositionSourceCondExp

open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.VisitRetainedPositionProjection ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ConditionalLawMap ColdStartV13.HeatNoiseScore
open scoped ProbabilityTheory MeasureTheory
noncomputable section

variable {Ω E V H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
local notation "G" => stdGaussian E

set_option maxHeartbeats 1400000 in
theorem position_score_source_pullback (ν₀ : Measure Ω) [IsProbabilityMeasure ν₀]
    (q : Measure (V×E)) [IsProbabilityMeasure q]
    (C : Measure H) [IsProbabilityMeasure C]
    (J : V →L[ℝ] H) {Y : Ω → H} {X₀ : Ω → E}
    (hY : Measurable Y) (hX₀ : Measurable X₀)
    (hChart : ν₀.map (fun ω => ((J.adjoint (Y ω),X₀ ω),remainder J (Y ω))) = q.prod C)
    (hQ : Integrable (Prod.snd : V×E → E) q)
    {v : ℝ} (hv : 0<v) :
    let μ := ν₀.prod G
    let X := fun z : Ω×E => heatObservation v (X₀ z.1,z.2)
    μ[fun z => -(Real.sqrt v)⁻¹ • z.2 |
      (inferInstance : MeasurableSpace (H×E)).comap (fun z => (Y z.1,X z))] =ᵐ[μ]
      fun z => logDensityScore (q.condKernel (J.adjoint (Y z.1))) v (X z) := by
  intro μ X
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Φ := fun ω => ((J.adjoint (Y ω),X₀ ω),remainder J (Y ω))
  have hΦ : Measurable Φ := ((J.adjoint.continuous.measurable.comp hY).prodMk hX₀).prodMk
    ((remainder J).continuous.measurable.comp hY)
  let M := (q.prod G).prod C
  let F := fun z : Ω×E => (((J.adjoint (Y z.1),X₀ z.1),z.2),remainder J (Y z.1))
  let S : ((V×E)×H)×E → ((V×E)×E)×H :=
    MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc
  have hm : Measurable (Prod.map (id : V×E → V×E) (Prod.swap : H×E → E×H)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have hS : Measurable S := MeasurableEquiv.prodAssoc.symm.measurable.comp
    (hm.comp MeasurableEquiv.prodAssoc.measurable)
  have hFM : Measurable (Prod.map Φ (id : E→E)) := hΦ.prodMap measurable_id
  have hF : Measurable F := hS.comp hFM
  have hFM_eq : μ.map F = M := by
    change μ.map (S ∘ Prod.map Φ id) = _
    rw [← Measure.map_map hS hFM]
    change ((ν₀.prod G).map (Prod.map Φ id)).map S = _
    rw [← Measure.map_prod_map ν₀ G hΦ measurable_id,Measure.map_id,hChart]
    change Measure.map (((MeasurableEquiv.prodAssoc (α:=V×E) (β:=E) (γ:=H)).symm ∘
      Prod.map id Prod.swap) ∘ MeasurableEquiv.prodAssoc) ((q.prod C).prod G) = _
    rw [← Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp hm)
        MeasurableEquiv.prodAssoc.measurable,(measurePreserving_prodAssoc q C G).map_eq,
      ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hm,
      ← Measure.map_prod_map q (C.prod G) measurable_id measurable_swap,
      Measure.map_id,Measure.prod_swap,(measurePreserving_prodAssoc q G C).symm.map_eq]
  let P := fun z : ((V×E)×E)×H => ((z.1.1.1,z.2),heatObservation v (z.1.1.2,z.1.2))
  have hP : Measurable P := by
    have hsum : Continuous (heatObservation (E:=E) v) := by unfold heatObservation; fun_prop
    exact ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd).prodMk
      (hsum.measurable.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  let f := fun z : ((V×E)×E)×H => -(Real.sqrt v)⁻¹ • z.1.2
  have hf : Integrable f M := by
    have hi : Integrable (id : E → E) G := IsGaussian.integrable_id
    exact ((hi.comp_snd q).smul _).comp_fst C
  have hf' : Integrable f (μ.map F) := by rwa [hFM_eq]
  let g := fun z : ((V×E)×E)×H =>
    logDensityScore (q.condKernel z.1.1.1) v (heatObservation v (z.1.1.2,z.1.2))
  have hA : M[f | (inferInstance : MeasurableSpace ((V×H)×E)).comap P] =ᵐ[M] g := by
    have hraw := (position_absolute_conditionals q C hv
      (measurable_id : Measurable (id : V×H → V×H)) hQ).2
    exact hraw.trans (independent_complement_position_score q C hv hQ)
  have hmapped : g =ᵐ[μ.map F] (μ.map F)[f | (inferInstance : MeasurableSpace ((V×H)×E)).comap P] := by
    rw [hFM_eq]
    exact hA.symm
  have hpull := (condExp_pullback μ hF hP hf' hmapped).symm
  let A := fun z : Ω×E => (Y z.1,X z)
  let chart : H×E → (V×H)×E := fun z => ((J.adjoint z.1,remainder J z.1),z.2)
  let back : (V×H)×E → H×E := fun z => (z.1.2+J z.1.1,z.2)
  have hchart : Measurable chart := by unfold chart; fun_prop
  have hback : Measurable back := by unfold back; fun_prop
  have hback_chart : back ∘ chart = id := by
    funext z
    apply Prod.ext
    · change remainder J z.1 + J (J.adjoint z.1) = z.1
      simp [remainder,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply]
    · rfl
  have hSigma : (inferInstance : MeasurableSpace ((V×H)×E)).comap (P ∘ F) =
      (inferInstance : MeasurableSpace (H×E)).comap A := by
    change (inferInstance : MeasurableSpace ((V×H)×E)).comap (chart ∘ A) = _
    rw [← MeasurableSpace.comap_comp]
    apply le_antisymm (MeasurableSpace.comap_mono hchart.comap_le)
    have hh := MeasurableSpace.comap_mono (g:=chart) hback.comap_le
    rw [MeasurableSpace.comap_comp,hback_chart,MeasurableSpace.comap_id] at hh
    exact MeasurableSpace.comap_mono hh
  rw [hSigma] at hpull
  exact hpull

end
end ColdStartV13.VisitPositionSourceCondExp
