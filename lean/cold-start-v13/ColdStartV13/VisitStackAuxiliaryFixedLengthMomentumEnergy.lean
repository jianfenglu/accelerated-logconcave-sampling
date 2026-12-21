import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
import ColdStartV13.VisitActualNativeMomentumEnergy

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualPhaseMomentumL2 (score phase_energy continuous_score)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitRankOneGaussian (replaceProjection read_replacement)
open scoped ENNReal ContDiff
noncomputable section
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M grid h) d
local notation "S" => State d (M grid h)

/-- Same actual retained momentum law read off the deterministic
fixed-length native chart, with no repeat selection of the spare. -/
theorem read (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    (observed Λ ζ s p hH E).map (rawRead b ∘ E.symm)=
      momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)) := by
  intro b
  let Q := lift (d:=d) b
  let μ := momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))
  let ζ' : Reduction grid (h+1) := hH ▸ ζ
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
    VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) (grid:=grid) (h:=h) hg ζ' hs hp
  have hObs : (observed Λ ζ s p hH (id : S→S)).map E=observed Λ ζ s p hH E := by
    let T : X×ArraySpace (ColdStartV13.ClockScheduledRetainedColumn.Total grid H+1) d→S :=
      take (grid:=grid) (d:=d) hH
    have hT : Measurable T := measurable_take (grid:=grid) (d:=d) hH
    change ((wide Λ ζ s p).map T).map (⇑E)=(wide Λ ζ s p).map ((⇑E : S→S) ∘ T)
    exact Measure.map_map hE.measurable hT
  have hC : Measurable (rawRead b ∘ E.symm) := (rawRead_meas b).comp hI.measurable
  have hc : (rawRead b ∘ E.symm) ∘ E=rawRead b := funext
    (fun z=>congrArg (rawRead b) (E.symm_apply_apply z))
  rw [←hObs,Measure.map_map hC hE.measurable,hc,
    VisitStackAuxiliaryFixedLengthRawDraw.actual Λ hg ζ hH hs hp,
    Measure.map_map (rawRead_meas b) (measurable_fill Q)]
  have hr : rawRead b ∘ fill Q=Prod.fst := by
    funext z
    exact Prod.ext rfl (read_replacement Q hQ z.1.2 z.2)
  rw [hr]
  change (μ.prod (stdGaussian A)).map Prod.fst=μ
  exact measurePreserving_fst.map_eq

/-- Real same-law normalized momentum moment, usable on the entire
original Ω support before the actual physical W operator is applied. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S≃S) (hE : Continuous E) (hI : Continuous E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    let K := (klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal
    (∫⁻ v,ENNReal.ofReal (‖observedMark k p b E v‖^2) ∂observed Λ ζ s p hH E)≤
      ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro b K
  let T := rawRead b ∘ E.symm
  let F : X×X→ℝ≥0∞ := fun z=>ENNReal.ofReal (‖score k p z‖^2)
  have hT : Measurable T := (rawRead_meas b).comp hI.measurable
  have hF : Measurable F := ((continuous_score k hk hkP p).norm.pow 2).measurable.ennreal_ofReal
  have hEq (y : S) : ‖observedMark k p b E y‖=‖score k p (T y)‖ :=
    (toDual ℝ X).symm.norm_map _
  simp_rw [hEq]
  change (∫⁻ y,F (T y) ∂observed Λ ζ s p hH E)≤_
  rw [←lintegral_map hF hT,read Λ hg ζ hH hs hp E hE hI]
  exact phase_energy Λ ν hKL hp k hk hkP hLaw

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy.read
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy.actual
