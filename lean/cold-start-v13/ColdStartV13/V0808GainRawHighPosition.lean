import ColdStartV13.V0808OldPositionFisher
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry
import ColdStartV13.VisitStackScheduledReference

/-! The original raw position part on the actual full observed chart
has exactly the phase Fisher cost before adding the already physically
defined position-lag contribution. No fresh position marginal is used. -/
namespace ColdStartV13.V0808GainRawHighPosition
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitInitialPositionCotangent (posScore)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.V0808ZeroClockPosition (compact positionRead)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808OldPositionFisher (prior potential reference)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitRankOneGaussian (read_replacement)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
variable {d n h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

theorem read_exact (C : Data d) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (b : Fin n→ℝ) (y : S n) :
    dx (fderiv ℝ (rawLog (prior C) (raw k b)) y)=
      position (compact k) (potential C) (rawRead b y) := by
  let P := prior C
  let : IsProbabilityMeasure P := (reference C).1
  let f := raw k b
  let g := rdens P (0:X→L[ℝ]A n) 0
  let G := ref P 1 (0:A n→L[ℝ]X)
  have hg : g=G := by simp [g,G,rdens]
  have hG (x : S n) : G x=
      VisitStackConditionalReference.heat P 1 x.1*stdDensity x.2 := by
    change ColdStartV13.HeatEquation.density P 1 (x.1+(0:A n→L[ℝ]X) x.2)*stdDensity x.2=_
    rw [zero_apply,add_zero,VisitStackScheduledReference.heat_eq,one_pow]
  have hRaw : rawLog P f=(Real.log ∘ f)-(Real.log ∘ g) := by
    funext x
    change Real.log (f x)-Real.log (VisitStackConditionalReference.heat P 1 x.1*stdDensity x.2)=
      Real.log (f x)-Real.log (g x)
    rw [hg,hG]
  have hF := raw_jets k hk hkP b
  have hgJ := (reference_density P (show 0<(1:ℝ) by norm_num) (0:A n→L[ℝ]X)).2
  have hfd : DifferentiableAt ℝ (Real.log ∘ f) y :=
    (hF.1.log (fun x=>(hF.2 x).ne')).differentiable (by norm_num) y
  have hgd : DifferentiableAt ℝ (Real.log ∘ g) y := by
    rw [hg]
    exact (hgJ.1.log (fun x=>(hgJ.2 x).ne')).differentiable (by norm_num) y
  apply ext_inner_right ℝ
  intro v
  have he := V0808ZeroClockPosition.actual P (0:X→L[ℝ]A n) k hk hkP b y v
  change posScore f g y v=inner ℝ (position _ _ _) v at he
  have hd : fderiv ℝ (Real.log ∘ f-Real.log ∘ g) y =
      fderiv ℝ (Real.log ∘ f) y-fderiv ℝ (Real.log ∘ g) y :=
    (hfd.hasFDerivAt.sub hgd.hasFDerivAt).fderiv
  rw [dx,toDual_symm_apply,hRaw,hd]
  exact he

/-- Pushing the original fixed-length E-observation back to its two
phase coordinates gives the genuine previous momentum-observed phase. -/
theorem original_map (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S (M C.p h)≃S (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let β := precisionGain p
    (observed Λ ζ s p H E).map (rawRead b ∘ E.symm)=momentumObservedLaw Λ β (√(1-β^2)) := by
  intro b β
  let ν := momentumObservedLaw Λ β (√(1-β^2))
  let F := fill (lift (d:=d) b)
  have hb := VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1
    (H ▸ ζ : Reduction C.p (h+1)) hs hp
  have hFill : rawRead b ∘ F=(Prod.fst : (X×X)×A (M C.p h)→X×X) := by
    funext y
    exact Prod.ext rfl (read_replacement (lift b) hb y.1.2 y.2)
  have hRaw : (observed Λ ζ s p H (id : S (M C.p h)→S (M C.p h))).map (rawRead b)=ν := by
    rw [VisitStackAuxiliaryFixedLengthRawDraw.actual Λ C.p1 ζ H hs hp]
    change ((ν.prod (stdGaussian (A (M C.p h)))).map F).map (rawRead b)=ν
    rw [Measure.map_map (rawRead_meas b) (measurable_fill _),hFill,←Measure.fst,Measure.fst_prod]
  have hPush : observed Λ ζ s p H E=(observed Λ ζ s p H
      (id : S (M C.p h)→S (M C.p h))).map E := by
    change (wide Λ ζ s p).map (⇑E ∘ take H)=((wide Λ ζ s p).map (take H)).map E
    rw [Measure.map_map hE.measurable (measurable_take H)]
  rw [hPush,Measure.map_map ((rawRead_meas b).comp hI.measurable) hE.measurable]
  rw [show (rawRead b ∘ ⇑E.symm) ∘ ⇑E=rawRead b from funext (fun y=>congrArg (rawRead b) (E.symm_apply_apply y))]
  exact hRaw

theorem paid (C : Data d) (H : C.H=h+1) (depth : ℕ) (ξ : ℝ)
    (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (E : S (M C.p h)≃S (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β := precisionGain p
    let ν := momentumObservedLaw Λ β (√(1-β^2))
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let U := fun y=>dx (fderiv ℝ (rawLog (prior C) (raw k b)) (E.symm y))
    let Γ := observed Λ ζ s p H E
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    MemLp U 2 Γ ∧ (∫ y,‖U y‖^2 ∂Γ)≤
      canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist) := by
  intro Λ hΛ β ν b U Γ hν
  let R := rawRead b ∘ E.symm
  let u := position (compact k) (potential C)
  have hR : Measurable R := (rawRead_meas b).comp hI.measurable
  have hMap : Γ.map R=ν := original_map C H Λ ζ hs hp E hE hI
  have hEq : U=u ∘ R := funext (fun y=>read_exact C k hk hkP b (E.symm y))
  obtain ⟨hLp,hPaid⟩ := V0808OldPositionFisher.actual C depth ξ hist step hp k hk hkP hν
  change MemLp u 2 ν at hLp
  change (∫ z,‖u z‖^2 ∂ν)≤_ at hPaid
  rw [hEq]
  rw [←hMap] at hLp hPaid
  exact ⟨hLp.comp_of_map hR.aemeasurable, 
    (integral_map hR.aemeasurable (hLp.aestronglyMeasurable.norm.pow 2)).symm.trans_le hPaid⟩

end
end ColdStartV13.V0808GainRawHighPosition

#assert_standard_axioms ColdStartV13.V0808GainRawHighPosition.read_exact
#assert_standard_axioms ColdStartV13.V0808GainRawHighPosition.original_map
#assert_standard_axioms ColdStartV13.V0808GainRawHighPosition.paid
#print axioms ColdStartV13.V0808GainRawHighPosition.read_exact
#print axioms ColdStartV13.V0808GainRawHighPosition.original_map
#print axioms ColdStartV13.V0808GainRawHighPosition.paid
