import ColdStartV13.OUMarkov
import ColdStartV13.VisitPositionSharedLaw

namespace ColdStartV13.VisitPositionProjectionJoin

open MeasureTheory Filter
open ColdStartV13.OUMarkov ColdStartV13.ConditionalLawMap ColdStartV13.VisitPositionSharedLaw
open scoped MeasureTheory
noncomputable section

abbrev obsSpace {Ω T : Type*} [MeasurableSpace T] (Y : Ω → T) :=
  (inferInstance : MeasurableSpace T).comap Y

variable {Ω N S A T F : Type*} [MeasurableSpace Ω] [MeasurableSpace N]
  [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace T]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
  [BorelSpace F] [MeasurableEq F]

/-- Join the independently verified actual upper mark and direct low mark
using the shared chronological low chart, preserving the same reference.
This formulation isolates elaboration of the chart's large concrete types. -/
theorem conditional_projection_join
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure N) [IsProbabilityMeasure ν]
    {U : Ω→S} (hU : Measurable U) {R : S×N→T} (hR : Measurable R)
    {φ : Ω→A} (hφ : Measurable φ) {ψ : Ω×N→A} (hψ : Measurable ψ)
    (hMap : (μ.prod ν).map ψ = μ.map φ)
    {Obs : A → T} (hObs : Measurable Obs)
    (hRead : Obs ∘ ψ = fun ω => R (U ω.1,ω.2))
    {f : A→F} (hf : Integrable f (μ.map φ))
    (hfEq : f ∘ ψ = (f ∘ φ) ∘ Prod.fst)
    {g : A→F} (hg : StronglyMeasurable g)
    {hi : Ω→F}
    (hHi : μ[f ∘ φ | (inferInstance : MeasurableSpace S).comap U] =ᵐ[μ] hi)
    (hLo : μ[f ∘ φ | (inferInstance : MeasurableSpace T).comap (Obs ∘ φ)] =ᵐ[μ] g ∘ φ)
    {s : T→F} (hs : StronglyMeasurable s)
    (hsi : Integrable (s ∘ Obs ∘ ψ) (μ.prod ν)) :
    (μ.prod ν)[(hi ∘ Prod.fst)-(s ∘ Obs ∘ ψ) |
      (inferInstance : MeasurableSpace T).comap (Obs ∘ ψ)] =ᵐ[μ.prod ν]
      (g ∘ ψ)-(s ∘ Obs ∘ ψ) := by
  let M := μ.prod ν
  have hf' : Integrable (f ∘ φ) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).1 hf
  have hUpM : Measurable (U ∘ (Prod.fst : Ω×N→Ω)) := hU.comp measurable_fst
  have hLowM : Measurable (Obs ∘ ψ) := hObs.comp hψ
  have ht := markov_sufficiency_prod (μ:=μ) (ν:=ν) hU hR hf'
  have hT : M[M[(f ∘ φ) ∘ Prod.fst | obsSpace (U ∘ (Prod.fst : Ω×N→Ω))] | obsSpace (Obs ∘ ψ)] =ᵐ[M] M[(f ∘ φ) ∘ Prod.fst | obsSpace (Obs ∘ ψ)] := by
    rw [hRead]
    exact (condExp_congr_ae ht.symm).trans
      (condExp_condExp_of_le le_sup_right (sup_le hUpM.comap_le (hR.comp (hUpM.prodMk measurable_snd)).comap_le))
  have hFst : M.map (Prod.fst : Ω×N→Ω) = μ := by
    change (μ.prod ν).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hfM : Integrable (f ∘ φ) (M.map (Prod.fst : Ω×N→Ω)) := by rwa [hFst]
  have hHiM : hi =ᵐ[M.map Prod.fst] (M.map Prod.fst)[f ∘ φ | (inferInstance : MeasurableSpace S).comap U] := by
    rw [hFst]
    exact hHi.symm
  have hUp' := (condExp_pullback M measurable_fst hU hfM hHiM).symm
  have hLo' := (condExp_same_chart_law M μ hψ hφ hMap hObs hf hg hLo.symm).symm
  rw [hfEq] at hLo'
  have hProj : M[hi ∘ Prod.fst | obsSpace (Obs ∘ ψ)] =ᵐ[M] g ∘ ψ :=
    (condExp_congr_ae hUp'.symm).trans (hT.trans hLo')
  have hHiInt : Integrable (hi ∘ Prod.fst) M := integrable_condExp.congr hUp'
  have hsM : StronglyMeasurable[obsSpace (Obs ∘ ψ)] (s ∘ Obs ∘ ψ) :=
    hs.comp_measurable (measurable_iff_comap_le.mpr le_rfl :
      @Measurable _ _ (obsSpace (Obs ∘ ψ)) _ (Obs ∘ ψ))
  have hRef := condExp_of_stronglyMeasurable hLowM.comap_le hsM hsi
  have hSub := condExp_sub hHiInt hsi (obsSpace (Obs ∘ ψ))
  rw [hRef] at hSub
  exact hSub.trans (hProj.sub (ae_eq_refl _))

end
end ColdStartV13.VisitPositionProjectionJoin
