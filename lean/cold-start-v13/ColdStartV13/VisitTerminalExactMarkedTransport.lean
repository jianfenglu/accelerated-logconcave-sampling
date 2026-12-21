import ColdStartV13.VisitTerminalRetainedNoise
import ColdStartV13.VisitTerminalLiveGainChart
namespace ColdStartV13.VisitTerminalMarkedOUChronology
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianObservationTwo
noncomputable section
set_option maxHeartbeats 700000
variable {Z E:Type*}[MeasurableSpace Z]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
 [MeasurableSpace E][BorelSpace E]
local notation "Γ" => stdGaussian E

/-- Keep the entire original bank, including the retained side and the
unprojected signed mark. Adding the actual OU attenuation to the upper
read is exactly one fresh Gaussian lower read, jointly with that bank. -/
theorem same_joint (ρ:Measure Z)[SFinite ρ](C:Z→E)(hC:Measurable C){α r:ℝ}(hα:α^2<1)(hr:r^2≤1):
    (ρ.prod ((Γ).prod Γ)).map
      (fun z:Z×(E×E)=>(z.1,r • (α • C z.1+√(1-α^2) • z.2.1)+√(1-r^2) • z.2.2))=
    (ρ.prod Γ).map (fun z:Z×E=>(z.1,(r*α) • C z.1+√(1-(r*α)^2) • z.2)):=by
  let a:=√(1-α^2)
  let b:=√(1-r^2)
  let g:=√(1-(r*α)^2)
  have hrg:(r*α)^2<1:=by
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg α) hr).trans_lt hα
  have hg:0<g:=sqrt_pos.mpr (sub_pos.mpr hrg)
  have ha:a^2=1-α^2:=sq_sqrt (sub_nonneg.mpr hα.le)
  have hb:b^2=1-r^2:=sq_sqrt (sub_nonneg.mpr hr)
  have hgs:g^2=1-(r*α)^2:=sq_sqrt (sub_nonneg.mpr hrg.le)
  have hvar:(r*a)^2+b^2=g^2:=by rw [mul_pow,ha,hb,hgs];ring
  have law:=VisitTerminalRetainedNoise.retained ρ (id:Z→Z) (fun z=>(r*α) • C z) measurable_id
    (hC.const_smul _) hg hvar
  simpa only [id_eq,smul_add,smul_smul,add_assoc] using law
end
end ColdStartV13.VisitTerminalMarkedOUChronology
#print axioms ColdStartV13.VisitTerminalMarkedOUChronology.same_joint
namespace ColdStartV13.VisitTerminalSameMarkedObservation
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
variable {A B Q S E:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace Q][MeasurableSpace S]
 [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- Transfer the marked Bayes identity on another realization of the same
entire joint law. Mere equality of the observed marginal does not suffice. -/
theorem same (μ:Measure A)[IsFiniteMeasure μ](ν:Measure B)[IsFiniteMeasure ν]
    (x:A→Q)(z:A→S)(y:B→Q)(w:B→S)(hx:Measurable x)(hz:Measurable z)(hy:Measurable y)(hw:Measurable w)
    (e:μ.map (fun a=>(x a,z a))=ν.map (fun b=>(y b,w b)))
    (F:S→E)(f:Q→E)(hF:StronglyMeasurable F)(hf:StronglyMeasurable f)
    (iF:Integrable (fun b=>F (w b)) ν)
    (hB:ν[(fun b=>F (w b))|MeasurableSpace.comap y inferInstance]=ᵐ[ν] (fun b=>f (y b))):
    μ[(fun a=>F (z a))|MeasurableSpace.comap x inferInstance]=ᵐ[μ] (fun a=>f (x a)):=by
  let A₀:=fun a=>(x a,z a)
  let B₀:=fun b=>(y b,w b)
  change μ.map A₀=ν.map B₀ at e
  have hA₀:Measurable A₀:=hx.prodMk hz
  have hB₀:Measurable B₀:=hy.prodMk hw
  have hX:μ.map x=ν.map y:=by
    have hh:=congrArg (fun ρ:Measure (Q×S)=>ρ.map Prod.fst) e
    rwa [Measure.map_map measurable_fst hA₀,Measure.map_map measurable_fst hB₀] at hh
  have iG:Integrable (fun b=>f (y b)) ν:=integrable_condExp.congr hB
  have i_F:Integrable (fun a=>F (z a)) μ:=by
    have h := (integrable_map_measure ((hF.comp_measurable measurable_snd).aestronglyMeasurable) hB₀.aemeasurable).mpr iF
    rw [←e] at h
    exact (integrable_map_measure ((hF.comp_measurable measurable_snd).aestronglyMeasurable) hA₀.aemeasurable).mp h
  have i_f:Integrable (fun a=>f (x a)) μ:=by
    have h := (integrable_map_measure hf.aestronglyMeasurable hy.aemeasurable).mpr iG
    rw [←hX] at h
    exact (integrable_map_measure hf.aestronglyMeasurable hx.aemeasurable).mp h
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le i_F (fun _ _ _=>i_f.integrableOn) ?_ ?_
  · intro U hU _
    obtain ⟨u,hu,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hU
    have huB:MeasurableSet[MeasurableSpace.comap y inferInstance] (y ⁻¹' u):=
      MeasurableSpace.measurableSet_comap.mpr ⟨u,hu,rfl⟩
    calc
      _ = ∫ b in y ⁻¹' u,f (y b) ∂ν:=by
        rw [←setIntegral_map hu hf.aestronglyMeasurable hx.aemeasurable,hX,
          setIntegral_map hu hf.aestronglyMeasurable hy.aemeasurable]
      _ = ∫ b in y ⁻¹' u,F (w b) ∂ν:=
        (integral_congr_ae (ae_restrict_of_ae hB.symm)).trans (setIntegral_condExp hy.comap_le iF huB)
      _ = _:=by
        have H:MeasurableSet (u ×ˢ (univ:Set S)):=hu.prod MeasurableSet.univ
        have a : A₀ ⁻¹' (u ×ˢ (univ:Set S))=x ⁻¹' u:=by ext a;simp [A₀]
        have b : B₀ ⁻¹' (u ×ˢ (univ:Set S))=y ⁻¹' u:=by ext b;simp [B₀]
        have c:∫ z in u ×ˢ (univ:Set S),F z.2 ∂μ.map A₀=∫ z in u ×ˢ (univ:Set S),F z.2 ∂ν.map B₀:=by rw [e]
        have hFF:StronglyMeasurable (fun z:Q×S=>F z.2):=hF.comp_measurable measurable_snd
        rw [setIntegral_map H hFF.aestronglyMeasurable hA₀.aemeasurable,
          setIntegral_map H hFF.aestronglyMeasurable hB₀.aemeasurable,a,b] at c
        exact c.symm
  · exact (hf.comp_measurable (comap_measurable x)).aestronglyMeasurable
end
end ColdStartV13.VisitTerminalSameMarkedObservation
#print axioms ColdStartV13.VisitTerminalSameMarkedObservation.same
