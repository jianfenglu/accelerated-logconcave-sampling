import ColdStartV13.V0808DirectActualPoint
import ColdStartV13.V0808DirectAnyHeightRead
import ColdStartV13.V0808MixedEarnedDelta
import ColdStartV13.V0808MixedT4RawRetainedDelta
import ColdStartV13.V0808DirectPositiveClockForce

/-! Identify the square of the exact native fitted time residual with the
already priced original compact root row, without identifying all array
coordinates or changing the high law. -/
namespace ColdStartV13.V0808DirectT4OuterDeltaRead
open Set MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal Gradient MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitLiteralTimeVelocity (chartT fitted)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta fitRead)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

theorem pointwise (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (y : D.Ambient) :
    delta D E t y =
      mark D.C.frame t (E.symm y).1 (readBlock (0:Fin (D.count+1)) (E.symm y).2) .delta := by
  rw [V0808MixedT4RawRetainedDelta.delta_literal D ht E y]
  exact V0808MixedDeltaPoint.actual D.C ht E (fun z=>he z) y

private def square (C : ColdStartV13.ClockScheduledHstarPrice.Data d) (t : ℝ) (q : Q) : ℝ≥0∞ :=
  ENNReal.ofReal (‖mark C.frame t q.1 q.2.1 .delta‖^2)

set_option maxHeartbeats 450000 in
private theorem square_meas (C : ColdStartV13.ClockScheduledHstarPrice.Data d)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) : Measurable (square C t) := by
  let B := ℝ×(X×X)
  let R : Q→B := fun q=>(t,(q.1,q.2.1))
  let f : B→X := fun q=>mark C.frame q.1 q.2.1 q.2.2 .delta
  let S : Set B := Icc (0:ℝ) (1/2) ×ˢ (univ : Set (X×X))
  have hR : Continuous R :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd.fst)
  have hMaps : MapsTo R univ S := fun _ _=>⟨ht,mem_univ _⟩
  have hf : ContinuousOn f S := V0808DirectPositiveClockForce.delta_cont C
  have hComp : ContinuousOn (f ∘ R) (univ : Set Q) := hf.comp hR.continuousOn hMaps
  have hΔ : Continuous (f ∘ R) := continuousOn_univ.mp hComp
  change Measurable (fun q : Q=>ENNReal.ofReal (‖(f ∘ R) q‖^2))
  exact (hΔ.norm.pow 2).measurable.ennreal_ofReal

private theorem chart_continuous (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    Continuous E ∧ Continuous E.symm := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  exact ⟨hE.continuous,hEi.continuous⟩

set_option maxHeartbeats 950000 in
private theorem raw_square (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (hp : 10≤p) (E : D.Ambient≃D.Ambient) (hE : Continuous E)
    (hEi : Continuous E.symm) (hφ : Measurable (square D.C t)) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let s := sampleLength (1/16) D.g₁ D.g₂
    (∫⁻ y, square D.C t ((E.symm y).1,(readBlock (0:Fin (D.count+1)) (E.symm y).2,(0:X)))
      ∂D.fullLaw E p) =
      pricedRead (grid:=D.C.p) D.C.H Λ s p (square D.C t) := by
  intro Λ s
  let k := V0808OldBracketL1.likelihood D.C D.depth D.ξ D.hist D.step p
  have hk := (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  have hRead := V0808DirectAnyHeightRead.actual D.C.frame D.depth hξ D.hist
    D.step D.H D.nw D.C.H D.time D.C.p1 D.g₁ D.g₂ D.paths hpaths hp
    k hk.1 hk.2.1 hk.2.2 E hE hEi (square D.C t) hφ
  exact hRead

/-- The actual Γ cost is the original zero-local-gain compact square at
the identical length and precision. All observed law inputs come from
the fixed original history, not a new density assumption. -/
theorem fixed (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let s := sampleLength (1/16) D.g₁ D.g₂
    (∫⁻ y,ENNReal.ofReal (‖delta D E t y‖^2) ∂D.fullLaw E p) =
      ∫⁻ x,V0808MixedEarnedDelta.original D.C Λ t s x p ∂Λ.fst := by
  intro Λ s
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  obtain ⟨hE,hEi⟩ := chart_continuous D ht E he
  calc
    _ = ∫⁻ y,square D.C t ((E.symm y).1,(readBlock (0:Fin (D.count+1)) (E.symm y).2,(0:X)))
        ∂D.fullLaw E p := by
      apply lintegral_congr
      intro y
      exact congrArg (fun x : X=>ENNReal.ofReal (‖x‖^2)) (pointwise D ht E he y)
    _ = pricedRead (grid:=D.C.p) D.C.H Λ s p (square D.C t) :=
      raw_square D hξ hpaths hp E hE hEi (square_meas D.C ht)
    _ = _ := V0808MixedEarnedDelta.literal D.C Λ t s p

end
end ColdStartV13.V0808DirectT4OuterDeltaRead

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterDeltaRead.pointwise
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterDeltaRead.fixed
