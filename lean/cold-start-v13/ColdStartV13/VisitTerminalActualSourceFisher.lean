import ColdStartV13.VisitTerminalSourceRelativeDensity
namespace ColdStartV13.VisitTerminalActualSourceFisher
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic X)
open ColdStartV13.VisitTerminalSourceRelativeDensity
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalNativeUpperScores (read)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitObservedPhaseDensityEnvelope (actual_observed_phase_density_envelope)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 800000

/-- On the exact native refreshed comparison phase, the position score
of (X,Vβ) costs at most the full old relative position Fisher. This is the
original phase *before* the tree; no spatial fourth bound is used as a
surrogate for the relative Fisher. -/
theorem actual {rows d:ℕ}{q L:ℝ}(F:Frame rows q L (X d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (hist:ℕ→ℝ×ℝ)(j:ℕ){β:ℝ}(hβ:0≤β)(hβ₁:β≤1)(J:X d→ℝ){B:NNReal}
    (hJ:LipschitzWith B (gradient J)):
    let Λ:=phaseLaw F depth ξ hist (j+1)
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    ∃P Q:Joint (X d)→ℝ,Λ.map (WithLp.toLp 2)=densityLaw volume P ∧
      ν.map (WithLp.toLp 2)=densityLaw volume Q ∧ ContDiff ℝ 2 P ∧ ContDiff ℝ 2 Q ∧
      (∀x,0<P x) ∧ (∀x,0<Q x) ∧ MemLp (intrinsic (dens Q) J) 2 ν ∧
      rms ν (intrinsic (dens Q) J)≤rms Λ (intrinsic (dens P) J):=by
  intro Λ ν
  let σ:=sqrt (1-β^2)
  have hβs:β^2≤1:=by nlinarith only [hβ,hβ₁,mul_nonneg (sub_nonneg.mpr hβ₁) (show 0≤1+β by linarith)]
  have hβσ:β^2+σ^2=1:=by dsimp only [σ];rw [Real.sq_sqrt (by linarith : 0≤1-β^2)];ring
  let T:=read (S:=X d) (E:=X d) β σ
  have tr:(fun z:(X d×X d)×X d=>T z)=observeMomentum β σ:=rfl
  have hν:(Λ.prod (stdGaussian (X d))).map T=ν:=
    congrArg ((Λ.prod (stdGaussian (X d))).map) tr
  let : IsProbabilityMeasure Λ:=(phaseLaw_hasMoment F depth ξ hist (j+1)).1
  let : IsProbabilityMeasure ν:=hν ▸ (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  have hΛ:HasMoment Λ:=(phaseLaw_hasMoment F depth ξ hist (j+1)).2
  have hM:HasMoment ν:=hν ▸ map_lipschitz T.lipschitzWith (prod_hasMoment hΛ (std_hasMoment (E:=X d)))
  have one:momentumObservedLaw Λ 1 (sqrt (1-(1:ℝ)^2))=Λ:=by
    rw [show sqrt (1-(1:ℝ)^2)=0 by norm_num,momentumObservedLaw]
    have e:observeMomentum (E:=X d) 1 0=Prod.fst:=by funext z;simp [observeMomentum]
    rw [e,measurePreserving_fst.map_eq]
  obtain ⟨hP,hDP,pP,BP,nBP,bP⟩:=actual_observed_phase_density_envelope F depth hξ hist j (β:=1) zero_le_one le_rfl
  obtain ⟨hQ,hDQ,pQ,BQ,nBQ,bQ⟩:=actual_observed_phase_density_envelope F depth hξ hist j hβ hβ₁
  rw [one] at hP
  have get {μ:Measure (X d×X d)}
      {f:Joint (X d)→ℝ}(h:μ.map (WithLp.toLp 2)=densityLaw volume f):
      ∃g, μ.map (WithLp.toLp 2)=densityLaw volume g ∧ g=f:=⟨f,h,rfl⟩
  obtain ⟨P,lp,eP⟩:=get hP
  obtain ⟨Q,lq,eQ⟩:=get hQ
  rw [←eP] at hDP pP bP
  rw [←eQ] at hDQ pQ bQ
  have pl:=original Λ P hDP.continuous lp
  have ql:=original ν Q hDQ.continuous lq
  have iP:=mem Λ hΛ P hDP pP nBP.le bP J hJ
  have iQ:=mem ν hM Q hDQ pQ nBQ.le bQ J hJ
  refine ⟨P,Q,lp,lq,hDP,hDQ,pP,pQ,iQ.1,?_⟩
  let : IsProbabilityMeasure (densityLaw (haar d) (dens P)):=pl ▸ (inferInstanceAs (IsProbabilityMeasure Λ))
  have law:((densityLaw (haar d) (dens P)).prod (stdGaussian (X d))).map T=densityLaw (haar d) (dens Q):=by
    rw [←pl,←ql];exact hν
  have c:=VisitTerminalSourcePositionFisher.contraction_native (haar d) (dens P) (dens Q)
    (hDP.comp (unpack d).symm.contDiff) (fun x=>pP ((unpack d).symm x))
    (hDQ.comp (unpack d).symm.contDiff) (fun x=>pQ ((unpack d).symm x)) β σ hβσ J
      hJ.continuous.measurable law (pl ▸ iP.1) (ql ▸ iQ.1.integrable (by norm_num))
      (ql ▸ iQ.2.integrable (by norm_num))
  rw [←pl,←ql] at c
  exact c
end
end ColdStartV13.VisitTerminalActualSourceFisher
#print axioms ColdStartV13.VisitTerminalActualSourceFisher.actual
