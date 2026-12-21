import ColdStartV13.VisitTerminalIndependentMarkedTower
import ColdStartV13.VisitTerminalExactMarkedTransport
namespace ColdStartV13.VisitTerminalActualMarkedProjection
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {Z A E F:Type*}[MeasurableSpace Z][MeasurableSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
 [NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
local notation "Γ" => stdGaussian E

/-- At a fixed coefficient, the actual lower signed read is the conditional
projection of the actual upper signed read under the further OU draw. The
proof preserves the raw momentum-mark bank before any conditioning; the
two conditioned versions are not an input equality. -/
theorem actual (ρ:Measure Z)[IsProbabilityMeasure ρ](Y:Z→A)(hY:Measurable Y)(C:Z→E)(hC:Measurable C)
    (f:Z→F)(hf:StronglyMeasurable f)(iF:Integrable f ρ)
    {α r:ℝ}(hα:α^2<1)(hr:r^2≤1)
    (u l:A×E→F)(hu:StronglyMeasurable u)(hl:StronglyMeasurable l):
    let μ:=ρ.prod Γ
    let H:=fun z:Z×E=>(Y z.1,α • C z.1+√(1-α^2) • z.2)
    let L:=fun z:Z×E=>(Y z.1,(r*α) • C z.1+√(1-(r*α)^2) • z.2)
    let R:=fun z:(A×E)×E=>(z.1.1,r • z.1.2+√(1-r^2) • z.2)
    let ν:=(μ.map H).prod Γ
    μ[(fun z=>f z.1)|MeasurableSpace.comap H inferInstance]=ᵐ[μ] (fun z=>u (H z)) →
    μ[(fun z=>f z.1)|MeasurableSpace.comap L inferInstance]=ᵐ[μ] (fun z=>l (L z)) →
    ν[(fun z=>u z.1)|MeasurableSpace.comap R inferInstance]=ᵐ[ν] (fun z=>l (R z)):=by
  intro μ H L R ν hHi hLo
  let ν₀:=μ.prod Γ
  let T:=fun z:(Z×E)×E=>(H z.1,z.2)
  let H₂:=R ∘ T
  let P:=fun z:(Z×E)×E=>z.1.1
  have mH:Measurable H:=by dsimp [H];fun_prop
  have mL:Measurable L:=by dsimp [L];fun_prop
  have mR:Measurable R:=by dsimp [R];fun_prop
  have mT:Measurable T:=(mH.comp measurable_fst).prodMk measurable_snd
  have mH₂:Measurable H₂:=mR.comp mT
  have mP:Measurable P:=measurable_fst.comp measurable_fst
  have hi:Integrable (fun z:Z×E=>f z.1) μ:=iF.comp_fst _
  have hTower:=VisitTerminalIndependentMarkedTower.independent μ Γ H mH R mR
    (fun z=>f z.1) u hi hu hHi
  have hJoint:ν₀.map (fun z=>(H₂ z,P z))=μ.map (fun z=>(L z,z.1)):=by
    let J:=fun z:Z×E=>((Y z.1,z.2),z.1)
    let c:=fun z:Z×(E×E)=>
      (z.1,r • (α • C z.1+√(1-α^2) • z.2.1)+√(1-r^2) • z.2.2)
    let d:=fun z:Z×E=>(z.1,(r*α) • C z.1+√(1-(r*α)^2) • z.2)
    have mJ:Measurable J:=( (hY.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst
    have mc:Measurable c:=by dsimp [c];fun_prop
    have md:Measurable d:=by dsimp [d];fun_prop
    have eq:=congrArg (fun η:Measure (Z×E)=>η.map J) (VisitTerminalMarkedOUChronology.same_joint ρ C hC hα hr)
    change ((ρ.prod ((Γ).prod Γ)).map c).map J=(μ.map d).map J at eq
    rw [Measure.map_map mJ mc,Measure.map_map mJ md,←Measure.prodAssoc_prod] at eq
    rw [Measure.map_map (mJ.comp mc) (MeasurableEquiv.prodAssoc.measurable)] at eq
    exact eq
  have hDown:=VisitTerminalSameMarkedObservation.same ν₀ μ H₂ P L Prod.fst mH₂ mP mL measurable_fst hJoint f l hf hl hi hLo
  have hL:ν₀[(fun z=>u (H z.1))|MeasurableSpace.comap H₂ inferInstance]=ᵐ[ν₀] (fun z=>l (H₂ z)):=
    hTower.symm.trans hDown
  have hν:ν₀.map T=ν:=by
    change (μ.prod Γ).map (Prod.map H id) = _
    rw [←Measure.map_prod_map _ _ mH measurable_id,Measure.map_id]
  have hJoint':ν.map (fun z=>(R z,z.1))=ν₀.map (fun z=>(H₂ z,H z.1)):=by
    rw [←hν,Measure.map_map (mR.prodMk measurable_fst) mT]
    rfl
  have iHigh:Integrable (fun z=>u (H z)) μ:=integrable_condExp.congr hHi
  exact VisitTerminalSameMarkedObservation.same ν ν₀ R Prod.fst H₂ (H ∘ Prod.fst) mR measurable_fst mH₂
    (mH.comp measurable_fst) hJoint' u l hu hl (iHigh.comp_fst _) hL
end
end ColdStartV13.VisitTerminalActualMarkedProjection
#print axioms ColdStartV13.VisitTerminalActualMarkedProjection.actual
