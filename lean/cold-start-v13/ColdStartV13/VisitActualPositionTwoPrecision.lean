import ColdStartV13.VisitActualPositionMarks
import ColdStartV13.VisitActualPositionTwoPrecisionLaw
import ColdStartV13.ConditionalLawMap
import ColdStartV13.VisitPositionSharedLaw
import ColdStartV13.VisitPositionProjectionJoin

namespace ColdStartV13.VisitActualPositionTwoPrecision
open MeasureTheory ProbabilityTheory Filter WithLp
open ColdStartV13.VisitActualPositionMarks ColdStartV13.VisitActualPositionTwoPrecisionLaw
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSpareChronologicalLaw
open ColdStartV13.ConditionalLawMap ColdStartV13.OUMarkov ColdStartV13.HeatNoiseScore
open ColdStartV13.VisitPositionSharedLaw ColdStartV13.VisitPositionProjectionJoin
open scoped ProbabilityTheory MeasureTheory
noncomputable section

variable {d : ℕ}
local notation "D" => Space d
local notation "G" => stdGaussian D
local notation "U" => ((D×D)×(Realization d×D))×D
local notation "Ω" => U×D

set_option maxHeartbeats 2500000 in
theorem actual_u_projection_two_precisions {grid : ℕ}
    (ρ : Measure (D×D)) [IsProbabilityMeasure ρ] (hX₀ : Integrable (Prod.snd : D×D → D) ρ)
    (H nw time : ℕ) (hgrid : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0≤ζ i) (hζ₁ : ∀ i, ζ i≤1)
    {p u v : ℝ} (hp : 10≤p) (hpu : p<u) (hv : 0<v)
    {s : D→D} (hs : StronglyMeasurable s)
    (hsi : Integrable (fun z : U => s (heatObservation v (z.1.1.2,z.2)))
      ((ρ.prod ((baseMeasure d).prod G)).prod G)) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let tags := actualMixedTags H time g₁ g₂ paths
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let e := spareCompletion η
    let j := Fin.last n
    let Q := lift (d:=d) e
    let Qᵤ := lift (d:=d) (observedColumn e j (precisionGain u))
    let Qₚ := lift (d:=d) (observedColumn e j (precisionGain p))
    let a := spareGain e j (precisionGain u)
    let _b := spareGain e j (precisionGain p)
    let θ := chronologicalGain (∑ i, (η i)^2) u p
    let μ := (ρ.prod ((baseMeasure d).prod G)).prod G
    let qᵤ := (ρ.prod G).map (fun z =>
      (gainRead (precisionGain u) (√(1-(precisionGain u)^2)) z.1.1 z.2,z.1.2))
    let qₚ := (ρ.prod G).map (fun z =>
      (gainRead (precisionGain p) (√(1-(precisionGain p)^2)) z.1.1 z.2,z.1.2))
    letI : IsProbabilityMeasure qᵤ := (Measure.isProbabilityMeasure_map_iff
      (by unfold gainRead; fun_prop)).2 inferInstance
    letI : IsProbabilityMeasure qₚ := (Measure.isProbabilityMeasure_map_iff
      (by unfold gainRead; fun_prop)).2 inferInstance
    let Y := fun z : U => attenuateSample Q (lift (basis j)) a (√(1-a^2))
      z.1.1.1 (taggedArray tags z.1.2.1,z.1.2.2)
    let X := fun z : U => heatObservation v (z.1.1.2,z.2)
    let S := fun z : Ω => (spareTransition j θ (Y z.1) z.2,X z.1)
    (μ.prod G)[fun z => logDensityScore (qᵤ.condKernel (Qᵤ.adjoint (Y z.1))) v (X z.1)-s (X z.1) |
      (inferInstance : MeasurableSpace (ArraySpace (n+1) d×D)).comap S] =ᵐ[μ.prod G]
      fun z => logDensityScore (qₚ.condKernel (Qₚ.adjoint (S z).1)) v (X z.1)-s (X z.1) := by
  intro n tags η e j Q Qᵤ Qₚ a b θ μ qᵤ qₚ Y X S
  let E := ArraySpace (n+1) d
  let M := μ.prod G
  let f : U→D := fun z => -(Real.sqrt v)⁻¹ • z.2
  have hG : Integrable (id : D→D) G := IsGaussian.integrable_id
  have hf : Integrable f μ := by
    change Integrable (fun z : U => -(Real.sqrt v)⁻¹ • z.2) ((ρ.prod ((baseMeasure d).prod G)).prod G)
    exact (hG.comp_snd (ρ.prod ((baseMeasure d).prod G))).smul (-(Real.sqrt v)⁻¹)
  let Uread : U→E×D := fun z => (Y z,X z)
  let R : (E×D)×D→E×D := fun z => (spareTransition j θ z.1.1 z.2,z.1.2)
  have hR : Measurable R := by unfold R spareTransition; fun_prop
  let Yₚ : U → E := fun z => attenuateSample Q (lift (basis j)) b (√(1-b^2))
      z.1.1.1 (taggedArray tags z.1.2.1,z.1.2.2)
  let Vread : U→E×D := fun z => (Yₚ z,X z)
  let φ₁ : U → (E×D)×D := fun z => (Vread z,z.2)
  let φ₂ : Ω → (E×D)×D := fun z => (S z,z.1.2)
  have hYr (k₀ : ℝ) : Measurable (fun z : U => attenuateSample Q (lift (basis j)) k₀ (√(1-k₀^2))
      z.1.1.1 (taggedArray tags z.1.2.1,z.1.2.2)) := by
    let F : D×(E×D)→E := fun z => attenuateSample Q (lift (basis j)) k₀ (√(1-k₀^2)) z.1 z.2
    have hF : Continuous F := by unfold F attenuateSample replaceProjection; fun_prop
    let k : U→D×(E×D) := fun z => (z.1.1.1,taggedArray (d:=d) tags z.1.2.1,z.1.2.2)
    have hk : Measurable k :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (((taggedArray_measurable (d:=d) tags).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    change Measurable (F ∘ k)
    exact hF.measurable.comp hk
  have hX : Measurable X := by
    have h : Continuous (heatObservation (E:=D) v) := by unfold heatObservation; fun_prop
    exact h.measurable.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have hU : Measurable Uread := (hYr a).prodMk hX
  have hV : Measurable Vread := (hYr b).prodMk hX
  let R' : Ω → (E×D)×D := fun z => (Uread z.1,z.2)
  have hUF : Measurable (Uread ∘ (Prod.fst : Ω → U)) := hU.comp measurable_fst
  have hNew : Measurable (Prod.snd : Ω → D) := measurable_snd
  have hR' : Measurable R' := hUF.prodMk hNew
  have hS : Measurable S := by
    change Measurable (R ∘ R')
    exact hR.comp hR'
  have hφ₁ : Measurable φ₁ := hV.prodMk measurable_snd
  have hφ₂ : Measurable φ₂ := hS.prodMk (measurable_snd.comp measurable_fst)
  have hEq : M.map φ₂ = μ.map φ₁ :=
    actual_mixed_two_precision_position_law ρ H nw time hgrid g₁ g₂ paths ζ hζ₀ hζ₁ (v:=v) hp hpu
  let : IsProbabilityMeasure qᵤ := (Measure.isProbabilityMeasure_map_iff
    (by unfold gainRead; fun_prop)).2 inferInstance
  let : IsProbabilityMeasure qₚ := (Measure.isProbabilityMeasure_map_iff
    (by unfold gainRead; fun_prop)).2 inferInstance
  let Uscore : U→D := fun z => logDensityScore (qᵤ.condKernel (Qᵤ.adjoint (Y z))) v (X z)
  let f₀ : (E×D)×D→D := fun z => -(Real.sqrt v)⁻¹ • z.2
  let proj : (E×D)×D → D×D := fun z => (Qₚ.adjoint z.1.1,z.1.2)
  let mark : D×D → D := fun z => logDensityScore (qₚ.condKernel z.1) v z.2
  let g₀ : (E×D)×D→D := mark ∘ proj
  have hfc : Continuous f₀ := by
    unfold f₀
    exact continuous_snd.const_smul (-(Real.sqrt v)⁻¹)
  have hcomp : Integrable (f₀ ∘ φ₁) μ := by
    change Integrable f μ
    exact hf
  have hf₀ : Integrable f₀ (μ.map φ₁) :=
    (integrable_map_measure hfc.measurable.stronglyMeasurable.aestronglyMeasurable
      hφ₁.aemeasurable).2 hcomp
  have hDir : μ[f₀ ∘ φ₁ | (inferInstance : MeasurableSpace (E×D)).comap (Prod.fst ∘ φ₁)] =ᵐ[μ]
      g₀ ∘ φ₁ :=
    actual_mixed_lower_absolute_mark ρ hX₀ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp hv
  have hfstE : Measurable (fun z : (E×D)×D => z.1.1) := measurable_fst.comp measurable_fst
  have hsndD : Measurable (fun z : (E×D)×D => z.1.2) := measurable_snd.comp measurable_fst
  have hproj : Measurable proj := (Qₚ.adjoint.continuous.measurable.comp hfstE).prodMk hsndD
  have hmark : StronglyMeasurable mark :=
    ColdStartV13.RetainedHeatNoiseScore.measurable_conditional_logScore qₚ.condKernel hv
  have hg₀ : StronglyMeasurable g₀ := by
    change StronglyMeasurable (mark ∘ proj)
    exact hmark.comp_measurable hproj
  have hHi : μ[f₀ ∘ φ₁ | (inferInstance : MeasurableSpace (E×D)).comap Uread] =ᵐ[μ] Uscore :=
    actual_mixed_lower_absolute_mark ρ hX₀ H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁
      (hp.trans hpu.le) hv
  let s₀ : E×D→D := s ∘ Prod.snd
  have hs₀ : StronglyMeasurable s₀ := hs.comp_measurable measurable_snd
  have hsI : Integrable (s₀ ∘ Prod.fst ∘ φ₂) M := hsi.comp_fst G
  have hObs : Measurable (Prod.fst : (E×D)×D → E×D) := measurable_fst
  exact @conditional_projection_join U D (E×D) ((E×D)×D) (E×D) D
    _ _ _ _ _ _ _ _ _ _ _
    μ _ G _ Uread hU R hR φ₁ hφ₁ φ₂ hφ₂ hEq Prod.fst hObs rfl
    f₀ hf₀ rfl g₀ hg₀ Uscore hHi hDir s₀ hs₀ hsI

end
end ColdStartV13.VisitActualPositionTwoPrecision
