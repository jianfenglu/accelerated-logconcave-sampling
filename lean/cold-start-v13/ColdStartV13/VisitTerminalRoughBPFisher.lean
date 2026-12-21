import ColdStartV13.VisitTerminalRoughSelectedFisher
import ColdStartV13.VisitStackAuxiliaryBPReindex
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitActualMovingGainLikelihood

namespace ColdStartV13.VisitTerminalRoughBPFisher
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitActualMixedArrayDensity (actual_mixed_observed_isometry)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas mapped_raw)
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens)
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open scoped ENNReal Gradient ContDiff ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1050000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- Literal old phase coordinates of the new packed observation. The Y
coordinate is undone by the same C inverse; it is not the observed Y
itself used as an old phase position. -/
def decode {m:ℕ}(b:Fin (m+1)→ℝ)(C:State d (m+1)≃State d (m+1)) :
    Block d m→X×X := fun z=>rawRead b (C.symm (unpack z))

/-- Original finite-p raw tape read with any specified genuine native
likelihood k. There is no new existential k after fixing the score. -/
theorem raw_phase (F:Frame rows q L X)(depth:ℕ)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    let n:=(paddedRows grid H nw g₁ g₂).length
    let η:=reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b:=observedColumn (spareCompletion η) (Fin.last n) β
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map (rawRead b)=ν := by
  intro Λ β ν n η b hK
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let f:=fun z:Joint X=>stdDensity z*k z
  have hf:Measurable f:=stdDensity_contDiff.continuous.measurable.mul hk.continuous.measurable
  have hLawF : densityLaw (stdGaussian (Joint X)) k=densityLaw volume f := by
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hk.continuous.measurable.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (stdDensity_pos z).le).symm
  have hn := native_likelihood_from_retained Λ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
    hp f hf (hK.trans hLawF)
  have hRaw : rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d)))
        (fun z=>k (WithLp.toLp 2 (rawRead b z))) := by
    refine hn.trans ?_
    congr 1
    funext z
    let w:=WithLp.toLp 2 (rawRead b z)
    change (stdDensity w*k w)/stdDensity w=k w
    field_simp [(stdDensity_pos w).ne']
  exact mapped_raw b
    (actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp)
    Λ _ β k hk.continuous.measurable hK hRaw

/-- Actual selected-k spatial Fisher bound on the literal packed B_p,
on the same μold × fresh final row law as the other terminal marks. -/
theorem actual (F:Frame rows q L X)(depth:ℕ){ξ:ℝ}(hξ:0<ξ)(hist:ℕ→ℝ×ℝ)(step H nw time:ℕ)
    (hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))(hpaths:Function.Injective paths)
    (ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ₀:∀i,0≤ζ i)(hζ₁:∀i,ζ i≤1)
    {p:ℝ}(hp:10≤p)(k P:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀z,0<k z)
    (hP:Continuous P)(pP:∀z,0≤P z)(J:X→ℝ){B:NNReal}(hJ:LipschitzWith B (gradient J))
    {m:ℕ}(e:(paddedRows grid H nw g₁ g₂).length=m)
    (C:State d (m+1)≃State d (m+1))(_hC:Continuous C)(_hI:Continuous C.symm)
    (_hs:∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (_ht:∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w) :
    let Λ:=phaseLaw F depth ξ hist (step+1)
    let β:=precisionGain p
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    let η : Fin m→ℝ:=fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let old:=(reindex (congrArg (·+1) e)
      (inputLaw F depth ξ hist step H nw time g₁ g₂ paths ζ)).map C
    let O:=hi (fun x:State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let u:=VisitTerminalRoughSelectedFisher.score k J ∘ decode b C
    Λ.map (WithLp.toLp 2)=densityLaw volume P →
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
      MemLp (u ∘ O) 2 (old.prod γ) ∧ rms (old.prod γ) (u ∘ O)≤rms Λ (intrinsic (dens P) J) := by
  subst m
  intro Λ β ν η b old O u lp lk
  let n:=(paddedRows grid H nw g₁ g₂).length
  let raw:=rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p
  have mm:Measurable (decode b C) := (rawRead_meas b).comp
    (_hI.measurable.comp (equiv d n).symm.continuous.measurable)
  have mP:Measurable (pack (m:=n) (d:=d)) := (equiv d n).continuous.measurable
  have mO:Measurable O := (measurable_hi (fun x:State d (n+1)=>x.1) measurable_fst
    (fun x i=>peek i.castSucc x) (Measurable.of_eval fun i=>(peek i.castSucc).continuous.measurable)
    (peek (Fin.last n)) (peek (Fin.last n)).continuous.measurable η).comp
    (measurable_const.prodMk measurable_id)
  have h0 : (old.prod γ).map O=(raw.map C).map pack :=
    VisitStackAuxiliaryBPReindex.actual F depth ξ hist step H nw time g₁ g₂ paths ζ p rfl C _hC _hs _ht
  have hD : ((old.prod γ).map O).map (decode b C)=ν := by
    rw [h0,Measure.map_map mm mP,Measure.map_map (mm.comp mP) _hC.measurable]
    have hT : (decode b C ∘ pack) ∘ C=rawRead b := by
      funext w
      change rawRead b (C.symm (unpack (pack (C w))))=rawRead b w
      rw [show unpack (pack (C w))=C w from (equiv d n).left_inv _,C.symm_apply_apply]
    rw [hT]
    exact raw_phase F depth ξ hist step H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk lk
  have mp:MeasurePreserving (decode b C ∘ O) (old.prod γ) ν :=
    ⟨mm.comp mO, by rw [←Measure.map_map mm mO, hD]⟩
  have hb:=precisionGain_bounds hp
  have hb₀:0≤β:=hb.1.le
  have hb₁:β≤1:=(sq_le_sq₀ hb₀ (by norm_num : (0:ℝ)≤1)).1 (by
    simpa only [one_pow] using hb.2.2)
  obtain ⟨mU,bU⟩:=VisitTerminalRoughSelectedFisher.selected F depth hξ hist step
    hb₀ hb₁ J hJ P k hP pP hk pk lp lk
  have normM:AEStronglyMeasurable (fun z=>‖VisitTerminalRoughSelectedFisher.score k J z‖^2)
      ((old.prod γ).map (decode b C ∘ O)) := mp.map_eq.symm ▸ mU.aestronglyMeasurable.norm.pow 2
  refine ⟨mU.comp_measurePreserving mp,?_⟩
  have eq:rms (old.prod γ) (u ∘ O)=rms ν (VisitTerminalRoughSelectedFisher.score k J) := by
    unfold rms
    rw [←mp.map_eq,integral_map mp.measurable.aemeasurable normM]
    rfl
  rw [eq]
  exact bU
end
end ColdStartV13.VisitTerminalRoughBPFisher
#print axioms ColdStartV13.VisitTerminalRoughBPFisher.raw_phase
#print axioms ColdStartV13.VisitTerminalRoughBPFisher.actual

