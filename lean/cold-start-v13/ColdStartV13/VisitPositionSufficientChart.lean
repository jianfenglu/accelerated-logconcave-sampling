import ColdStartV13.VisitRankOneGaussian
import ColdStartV13.VisitSpareAttenuation

namespace ColdStartV13.VisitPositionSufficientChart
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitRankOneGaussian
open scoped ProbabilityTheory
noncomputable section

variable {H V X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace X]

omit [BorelSpace V] in
/-- No Gaussian density is required on the complement subspace. Its law
is the residual pushforward of the original standard array. The chart
retains the latent position jointly with the sufficient momentum. -/
theorem chart_replacement_law (ρ : Measure (V×X)) [IsProbabilityMeasure ρ]
    (J : V →L[ℝ] H) (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ V) :
    (ρ.prod (stdGaussian H)).map (fun z : (V×X)×H =>
      ((J.adjoint (replaceProjection J z.1.1 z.2), z.1.2),
        remainder J (replaceProjection J z.1.1 z.2))) =
      ρ.prod ((stdGaussian H).map (remainder J)) := by
  have hr (p : V) (z : H) :
      remainder J (replaceProjection J p z) = remainder J z := by
    conv_lhs => unfold remainder
    rw [sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, read_replacement J hJ]
    unfold replaceProjection remainder
    simp only [sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  simp_rw [read_replacement J hJ,hr]
  change (ρ.prod (stdGaussian H)).map (Prod.map id (remainder J)) = _
  rw [← Measure.map_prod_map ρ (stdGaussian H) measurable_id (remainder J).continuous.measurable,
    Measure.map_id]

/-- Exact invertibility onto the sufficient-read/residual chart for
sigma-fields, not merely equality in law. -/
theorem chart_keeps_all_observations {Ω : Type*} (J : V →L[ℝ] H)
    (Y : Ω → H) :
    (inferInstance : MeasurableSpace (V×H)).comap
      (fun z => (J.adjoint (Y z),remainder J (Y z))) =
      (inferInstance : MeasurableSpace H).comap Y := by
  let φ : H → V×H := fun y => (J.adjoint y,remainder J y)
  let ψ : V×H → H := fun z => z.2+J z.1
  have hφ : Measurable φ := J.adjoint.continuous.measurable.prodMk (remainder J).continuous.measurable
  have hψ : Measurable ψ := measurable_snd.add (J.continuous.measurable.comp measurable_fst)
  have he : ψ ∘ φ = id := by
    funext x
    change remainder J x + J (J.adjoint x) = x
    simp [remainder,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
  change (inferInstance : MeasurableSpace (V×H)).comap (φ ∘ Y) = _
  rw [← MeasurableSpace.comap_comp]
  apply le_antisymm (MeasurableSpace.comap_mono hφ.comap_le)
  have hh := MeasurableSpace.comap_mono (g:=φ) hψ.comap_le
  rw [MeasurableSpace.comap_comp,he,MeasurableSpace.comap_id] at hh
  exact MeasurableSpace.comap_mono hh

open ColdStartV13.VisitSpareAttenuation in
/-- Lift the actual spare attenuation identity *jointly with arbitrary
latent position and momentum*. Prior mixing does not change the source
Gaussian realization or drop position-momentum dependence. -/
theorem spare_attenuation_joint_with_position
    (ρ : Measure (V×X)) [IsProbabilityMeasure ρ] (J K Q : V →L[ℝ] H)
    (hJ : J.adjoint.comp J = ContinuousLinearMap.id ℝ V)
    (hK : K.adjoint.comp K = ContinuousLinearMap.id ℝ V)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ V)
    {a b β σ : ℝ} (hab : a^2+b^2=1) (hβσ : β^2+σ^2=1)
    (hCol : (shrink K a).comp J = β • Q) :
    (ρ.prod ((stdGaussian H).prod (stdGaussian V))).map
      (fun z : (V×X)×(H×V) => (attenuateSample J K a b z.1.1 z.2,z.1.2)) =
    (ρ.prod ((stdGaussian H).prod (stdGaussian V))).map
      (fun z : (V×X)×(H×V) => (canonicalGainSample Q β σ z.1.1 z.2,z.1.2)) := by
  let Ω := (V×X)×(H×V)
  let γ := (stdGaussian H).prod (stdGaussian V)
  let A : Ω → H×X := fun z => (attenuateSample J K a b z.1.1 z.2,z.1.2)
  let B : Ω → H×X := fun z => (canonicalGainSample Q β σ z.1.1 z.2,z.1.2)
  have hA : Measurable A := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    let T : V×(H×V) → H := fun z => attenuateSample J K a b z.1 z.2
    have hT : Continuous T := by unfold T attenuateSample replaceProjection; fun_prop
    exact hT.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB : Measurable B := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    let T : V×(H×V) → H := fun z => canonicalGainSample Q β σ z.1 z.2
    have hT : Continuous T := by unfold T canonicalGainSample; fun_prop
    exact hT.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  change (ρ.prod γ).map A = (ρ.prod γ).map B
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hA, lintegral_map hf hB]
  change (∫⁻ z, (f ∘ A) z ∂ρ.prod γ) = ∫⁻ z, (f ∘ B) z ∂ρ.prod γ
  rw [lintegral_prod _ (hf.comp hA).aemeasurable, lintegral_prod _ (hf.comp hB).aemeasurable]
  apply lintegral_congr
  intro x
  let f' := fun y : H => f (y,x.2)
  have hf' : Measurable f' := hf.comp (measurable_id.prodMk measurable_const)
  have ha : Measurable (attenuateSample J K a b x.1) := by
    unfold attenuateSample replaceProjection
    fun_prop
  have hb : Measurable (canonicalGainSample Q β σ x.1) := by
    unfold canonicalGainSample
    fun_prop
  change (∫⁻ z, f' (attenuateSample J K a b x.1 z) ∂γ) =
      ∫⁻ z, f' (canonicalGainSample Q β σ x.1 z) ∂γ
  rw [← lintegral_map hf' ha,← lintegral_map hf' hb,
    spare_attenuation_law J K Q hJ hK hQ hab hβσ hCol]


/-- In the canonical reduced moving-column sample, the actual
observed momentum and latent position remain jointly distributed,
with an independent orthogonal array complement. -/
theorem canonical_gain_joint_chart
    (ρ : Measure (V×X)) [IsProbabilityMeasure ρ] (Q : V →L[ℝ] H)
    (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ V) (β σ : ℝ) :
    let R := fun z : (V×X)×V => (β • z.1.1+σ • z.2,z.1.2)
    let g := fun z : (V×X)×(H×V) =>
      ColdStartV13.VisitSpareAttenuation.canonicalGainSample Q β σ z.1.1 z.2
    (ρ.prod ((stdGaussian H).prod (stdGaussian V))).map
      (fun z => ((Q.adjoint (g z),z.1.2),remainder Q (g z))) =
    ((ρ.prod (stdGaussian V)).map R).prod ((stdGaussian H).map (remainder Q)) := by
  intro R g
  let S : (V×X)×(H×V) → ((V×X)×V)×H :=
    MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap
  have hM : Measurable (Prod.map (id : V×X → V×X) (Prod.swap : H×V → V×H)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  have hS : Measurable S := MeasurableEquiv.prodAssoc.symm.measurable.comp hM
  have hR : Measurable R := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    let F := fun z : V×V => β • z.1+σ • z.2
    have hF : Continuous F := by unfold F; fun_prop
    exact hF.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hLaw : (ρ.prod ((stdGaussian H).prod (stdGaussian V))).map S =
      (ρ.prod (stdGaussian V)).prod (stdGaussian H) := by
    unfold S
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hM,
      ← Measure.map_prod_map ρ ((stdGaussian H).prod (stdGaussian V)) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap,
      (measurePreserving_prodAssoc ρ (stdGaussian V) (stdGaussian H)).symm.map_eq]
  let C := fun z : (V×X)×H =>
    ((Q.adjoint (replaceProjection Q z.1.1 z.2),z.1.2),remainder Q (replaceProjection Q z.1.1 z.2))
  have hC : Measurable C := by
    let L := fun z : V×H => replaceProjection Q z.1 z.2
    have hL : Continuous L := by unfold L replaceProjection; fun_prop
    have h : Measurable (fun z : (V×X)×H => replaceProjection Q z.1.1 z.2) :=
      hL.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact ((Q.adjoint.continuous.measurable.comp h).prodMk
      (measurable_snd.comp measurable_fst)).prodMk ((remainder Q).continuous.measurable.comp h)
  have he : (fun z : (V×X)×(H×V) => ((Q.adjoint (g z),z.1.2),remainder Q (g z))) =
      C ∘ Prod.map R id ∘ S := by
    funext z
    have hg : g z = replaceProjection Q (β • z.1.1 + σ • z.2.2) z.2.1 := by
      dsimp [g,ColdStartV13.VisitSpareAttenuation.canonicalGainSample]
      exact (replaceProjection_split Q _ _).symm
    rw [hg]
    rfl
  have hRM : Measurable (Prod.map R (id : H→H)) := hR.prodMap measurable_id
  rw [he,← Measure.map_map hC (hRM.comp hS),← Measure.map_map hRM hS,hLaw,
    ← Measure.map_prod_map _ _ hR measurable_id,Measure.map_id]
  exact chart_replacement_law _ Q hQ


end
end ColdStartV13.VisitPositionSufficientChart
