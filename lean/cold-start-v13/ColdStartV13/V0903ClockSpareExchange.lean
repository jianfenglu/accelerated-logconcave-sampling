import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitSparePhysical
import ColdStartV13.VisitSubarrayCoordinates
import ColdStartV13.VisitObservedPhaseWhite

/-! The same old phase, including its position–momentum dependence, under
the finite-precision spare attenuation at every deterministic length. -/
namespace ColdStartV13.V0903ClockSpareExchange
open Set MeasureTheory ProbabilityTheory Real
open VisitArrayConditioning (Space ArraySpace lift lift_apply lift_isometry)
open VisitSpareAttenuation (attenuateSample canonicalGainSample spare_attenuation_law shrink)
open VisitSparePhysical (basis basis_unit spareGain precisionGain observedColumn column_after_shrink scaledSpare)
open VisitSubarrayCoordinates (spareCompletion spareCompletion_unit)
open VisitRankOneGaussian (replaceProjection replaceProjection_split)
open VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
noncomputable section
variable {n d:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "Γ" => stdGaussian A
local notation "γ" => stdGaussian X

/-- Position is unchanged, and finite precision uses the actual p likelihood,
not a β=1 law or independently resampled old phase. -/
theorem actual (Λ:Measure (X×X))[IsProbabilityMeasure Λ](η:Fin n→ℝ)
    (hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p):
    let e:=spareCompletion η
    let j:=Fin.last n
    let β:=precisionGain p
    let σ:=spareGain e j β
    let τ:=sqrt (1-σ^2)
    let b:=observedColumn e j β
    (Λ.prod ((Γ).prod γ)).map (fun z=> (z.1.1,
      attenuateSample (lift e) (lift (basis j)) σ τ z.1.2 z.2))=
    ((momentumObservedLaw Λ β (sqrt (1-β^2))).prod Γ).map
      (fun z=>(z.1.1,replaceProjection (lift b) z.1.2 z.2)):=by
  intro e j β σ τ b
  let K:=lift (d:=d) (basis j)
  let J:=lift (d:=d) e
  let Q:=lift (d:=d) b
  let δ:=sqrt (1-β^2)
  let P:=(X×X)×(A×X)
  let old:P→X×A:=fun z=>(z.1.1,attenuateSample J K σ τ z.1.2 z.2)
  let can:P→X×A:=fun z=>(z.1.1,canonicalGainSample Q β δ z.1.2 z.2)
  let fill:(X×X)×A→X×A:=fun z=>(z.1.1,replaceProjection Q z.1.2 z.2)
  have mo:Measurable old:=by dsimp [old,attenuateSample,replaceProjection];fun_prop
  have mc:Measurable can:=by dsimp [can,canonicalGainSample,replaceProjection];fun_prop
  have mf:Measurable fill:=by dsimp [fill,replaceProjection];fun_prop
  have he:=spareCompletion_unit η (by linarith : ∑i,(η i)^2≤1)
  have hρ:0<e j:=by
    change 0<Fin.snoc (α:=fun _=>ℝ) η (sqrt (1-∑i,(η i)^2)) (Fin.last n)
    rw [Fin.snoc_last];exact sqrt_pos.mpr (by linarith)
  have hρ2:(e j)^2=1-∑i,(η i)^2:=by
    change (Fin.snoc (α:=fun _=>ℝ) η (sqrt (1-∑i,(η i)^2)) (Fin.last n))^2=_
    rw [Fin.snoc_last,sq_sqrt (by linarith)]
  obtain ⟨hβ,hb1,hb2⟩:=precisionGain_bounds hp
  change 0<β at hβ
  change 10/11≤β^2 at hb1
  change β^2≤1 at hb2
  obtain ⟨hs,hb⟩:=column_geometry e j β he hρ (by rw [hρ2];linarith) hb2 hβ
  have hco:(shrink K σ).comp J=β • Q:=by
    rw [show (shrink K σ).comp J=lift (scaledSpare e j σ) from column_after_shrink e j σ]
    ext x ij
    rw [lift_apply]
    change scaledSpare e j σ ij.1*x ij.2=β*(observedColumn e j β ij.1*x ij.2)
    unfold observedColumn
    change scaledSpare e j σ ij.1*x ij.2=β*(scaledSpare e j σ ij.1/β*x ij.2)
    field_simp [hβ.ne']
  have law (u:X):(((Γ).prod γ).map (attenuateSample J K σ τ u))=
      ((Γ).prod γ).map (canonicalGainSample Q β δ u):=by
    apply spare_attenuation_law _ _ _ (lift_isometry _ he) (lift_isometry _ (basis_unit j))
      (lift_isometry _ hb) _ _ hco u
    · dsimp only [τ];rw [sq_sqrt (sub_nonneg.mpr hs)];ring
    · dsimp only [δ];rw [sq_sqrt (sub_nonneg.mpr hb2)];ring
  have same:(Λ.prod ((Γ).prod γ)).map old=(Λ.prod ((Γ).prod γ)).map can:=by
    apply Measure.ext_of_lintegral
    intro G mG
    rw [lintegral_map mG mo,lintegral_map mG mc]
    change (∫⁻z,(G ∘ old) z ∂Λ.prod ((Γ).prod γ))=∫⁻z,(G ∘ can) z ∂Λ.prod ((Γ).prod γ)
    rw [lintegral_prod _ (mG.comp mo).aemeasurable,lintegral_prod _ (mG.comp mc).aemeasurable]
    apply lintegral_congr;intro u
    let F:=fun a:A=>G (u.1,a)
    have mF:Measurable F:=mG.comp (measurable_const.prodMk measurable_id)
    have ma:Measurable (attenuateSample J K σ τ u.2):=by unfold attenuateSample replaceProjection;fun_prop
    have mb:Measurable (canonicalGainSample Q β δ u.2):=by unfold canonicalGainSample;fun_prop
    change (∫⁻z,F (attenuateSample J K σ τ u.2 z) ∂(Γ).prod γ)=∫⁻z,F (canonicalGainSample Q β δ u.2 z) ∂(Γ).prod γ
    rw [←lintegral_map mF ma,←lintegral_map mF mb,law]
  let S:P→((X×X)×X)×A:=MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap
  have mSwap:Measurable (Prod.map (id:X×X→X×X) (Prod.swap:A×X→X×A)):=
    measurable_id.prodMap measurable_swap
  have mS:Measurable S:=MeasurableEquiv.prodAssoc.symm.measurable.comp mSwap
  let : IsProbabilityMeasure (Γ) := inferInstance
  let : IsProbabilityMeasure (γ) := inferInstance
  let : IsProbabilityMeasure ((Γ).prod γ) := Measure.prod.instIsProbabilityMeasure _ _
  have hS:(Λ.prod ((Γ).prod γ)).map S=(Λ.prod γ).prod Γ:=by
    unfold S
    rw [←Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable mSwap,
      ←Measure.map_prod_map Λ ((Γ).prod γ) (measurable_id : Measurable (id:X×X→X×X)) (measurable_swap : Measurable (Prod.swap:A×X→X×A)),Measure.map_id,
      Measure.prod_swap,(measurePreserving_prodAssoc Λ γ Γ).symm.map_eq]
  let obs:=observeMomentum (E:=X) β δ
  have mObs:Measurable obs:=by
    change Measurable (fun z:(X×X)×X=>(z.1.1,β • z.1.2+δ • z.2))
    fun_prop
  have mPair:Measurable (Prod.map obs (id:A→A)):=mObs.prodMap measurable_id
  have eq:can=fill ∘ Prod.map obs id ∘ S:=by
    funext z;refine Prod.ext ?_ ?_
    · rfl
    change canonicalGainSample Q β δ z.1.2 z.2=replaceProjection Q (β • z.1.2+δ • z.2.2) z.2.1
    exact (replaceProjection_split Q _ _).symm
  change (Λ.prod ((Γ).prod γ)).map old=(((Λ.prod γ).map obs).prod Γ).map fill
  rw [same,eq,←Measure.map_map mf (mPair.comp mS),←Measure.map_map mPair mS,hS,
    ←Measure.map_prod_map _ _ mObs measurable_id,Measure.map_id]

end
end ColdStartV13.V0903ClockSpareExchange
#assert_standard_axioms ColdStartV13.V0903ClockSpareExchange.actual
