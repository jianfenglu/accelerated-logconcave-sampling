import ColdStartV13.VisitTerminalLiveGainChart
namespace ColdStartV13.VisitTerminalIndependentMarkedTower
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 750000
variable {Z U V G E:Type*}[MeasurableSpace Z][MeasurableSpace U][MeasurableSpace V]
 [MeasurableSpace G][NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- Extending the exact upper read by independent row noise and conditioning
on a further measurable read cannot distinguish the old mark from its
actual upper conditional mean. No conditional law version is chosen. -/
theorem independent (μ:Measure Z)[IsFiniteMeasure μ](γ:Measure G)[IsFiniteMeasure γ]
    (H:Z→U)(hH:Measurable H)(R:U×G→V)(hR:Measurable R)
    (f:Z→E)(g:U→E)(hf:Integrable f μ)(hg:StronglyMeasurable g)
    (hg₀:μ[f|MeasurableSpace.comap H inferInstance]=ᵐ[μ] (fun z=>g (H z))):
    let ν:=μ.prod γ
    let T:=fun z:Z×G=>(H z.1,z.2)
    let L:=R ∘ T
    ν[(fun z=>f z.1)|MeasurableSpace.comap L inferInstance]=ᵐ[ν]
       ν[(fun z=>g (H z.1))|MeasurableSpace.comap L inferInstance]:=by
  intro ν T L
  have hm:=(hH.comap_le)
  have hT:Measurable T:=(hH.comp measurable_fst).prodMk measurable_snd
  have hB:=(hT.comap_le)
  have hab:MeasurableSpace.comap L inferInstance ≤ MeasurableSpace.comap T inferInstance:=by
    change MeasurableSpace.comap (R ∘ T) inferInstance ≤ MeasurableSpace.comap T inferInstance
    rw [←MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hR.comap_le
  have hf':Integrable (fun z:Z×G=>f z.1) ν:=hf.comp_fst γ
  have hi:Integrable (fun z=>g (H z)) μ:=integrable_condExp.congr hg₀
  have hi':Integrable (fun z:Z×G=>g (H z.1)) ν:=hi.comp_fst γ
  have hI:((fun z:Z×G=>g (H z.1)))=ᵐ[ν] ν[(fun z=>f z.1)|MeasurableSpace.comap T inferInstance]:=by
    refine ae_eq_condExp_of_forall_setIntegral_eq hB hf' (fun _ _ _=>hi'.integrableOn) ?_ ?_
    · intro S hS _
      obtain ⟨s,hs,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hS
      have ht:MeasurableSet (T ⁻¹' s):=hT hs
      rw [←integral_indicator ht,←integral_indicator ht,
        integral_prod_symm _ (hi'.indicator ht),integral_prod_symm _ (hf'.indicator ht)]
      apply integral_congr_ae
      refine ae_of_all _ (fun b=>?_ )
      let t:= (fun u:U=>(u,b)) ⁻¹' s
      have ht':MeasurableSet t:=(measurable_id.prodMk measurable_const) hs
      have htM:MeasurableSet[MeasurableSpace.comap H inferInstance] (H ⁻¹' t):=MeasurableSpace.measurableSet_comap.mpr ⟨t,ht',rfl⟩
      have he₁:(fun z:Z=>(T ⁻¹' s).indicator (fun u=>g (H u.1)) (z,b))=
        (H ⁻¹' t).indicator (fun z=>g (H z)):=by
        funext z
        by_cases hx:H z∈t
        · have htx:T (z,b)∈s:=hx
          simp [Set.indicator,htx,hx]
        · have htx:T (z,b)∉s:=hx
          simp [Set.indicator,htx,hx]
      have he₂:(fun z:Z=>(T ⁻¹' s).indicator (fun u=>f u.1) (z,b))=
        (H ⁻¹' t).indicator f:=by
        funext z
        by_cases hx:H z∈t
        · have htx:T (z,b)∈s:=hx
          simp [Set.indicator,htx,hx]
        · have htx:T (z,b)∉s:=hx
          simp [Set.indicator,htx,hx]
      change (∫ z:Z,(T ⁻¹' s).indicator (fun u=>g (H u.1)) (z,b) ∂μ)=
        ∫ z:Z,(T ⁻¹' s).indicator (fun u=>f u.1) (z,b) ∂μ
      rw [he₁,he₂,integral_indicator (hH ht'),integral_indicator (hH ht')]
      exact (integral_congr_ae (ae_restrict_of_ae hg₀.symm)).trans (setIntegral_condExp hm hf htM)
    · exact (hg.comp_measurable (measurable_fst.comp (comap_measurable T))).aestronglyMeasurable
  exact (condExp_condExp_of_le hab hB).symm.trans (condExp_congr_ae hI.symm)
end
end ColdStartV13.VisitTerminalIndependentMarkedTower
#print axioms ColdStartV13.VisitTerminalIndependentMarkedTower.independent
