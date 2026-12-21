import ColdStartV13.V0808TimeMixedNativeTrace
import ColdStartV13.V0808ScheduledLiteralRate
import ColdStartV13.V0808DirectOriginalClockConditional

/-! The fixed-precision derivative used by the exact closed clock is the
direct original term plus the original signed tape term. Do not use the
full direct-plus-leading bound as an estimate of a remainder. -/
namespace ColdStartV13.V0808TimeOriginalRateSplit
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open scoped Gradient MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.VisitNativeAncestralDensity (rawLaw)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPairAdjoint (purePart bil)
open ColdStartV13.VisitRelativePairAdjoint (post extra)
open ColdStartV13.VisitLiteralTimeVelocity (chartT chart_velocity fitted)
open ColdStartV13.VisitTimeChartJacobi (adv)
open ColdStartV13.VisitInitialReferencePDE (rdens initVel)
open ColdStartV13.VisitInitialPureCancellation (I)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.VisitNativeTranslatedReference (reference_density)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4RawScalarTape (split_meas)
open ColdStartV13.V0808MixedT4RawRetainedDelta (delta_literal)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
open ColdStartV13.V0808MixedT4NativeQ (f original_f)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative)
open ColdStartV13.V0808DirectOriginalClockConditional (pureClock)
open ColdStartV13.V0808DirectT4OuterFaceRead (radius)
open ColdStartV13.V0808TimeMixedNativeColumn (L)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808ClosedNativeProduct (joint positionDir spareDir)
open ColdStartV13.V0808ScheduledLiteralRate (literal)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

set_option maxHeartbeats 1300000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (e : ℝ→D.Ambient≃D.Ambient) (he : D.Chart t (e t)) (rp : D.Factor (e t) p) :
    let E := e t
    let μ := D.fullLaw E p
    let k := likelihood D.C D.depth D.ξ D.hist D.step p
    let A := pureClock D.C t p D.H D.nw D.g₁ D.g₂ k E
    let M := lowerDerivative D E t p
    Integrable A μ → Integrable M (μ.map (split D.spare)) →
      literal D.C D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction e (t,p)=
        (∫ y,A y ∂μ)+(∫ w,M w ∂μ.map (split D.spare))/spareVariance D.retainedMass p := by
  intro E μ k A M hA hM
  let C := D.C
  let R := D.rootMap
  let B := initVel (logDensity D.reference (1-t^2)) R t
  let Q := rdens D.reference R t
  let α := (radius D p)⁻¹
  let V := fun y=>I R (delta D E t y)
  let U : D.Ambient→ℝ := fun y=>M (split D.spare y)/spareVariance D.retainedMass p
  let L' := fun y=>Real.log (f D E p y)-Real.log (Q y)
  let μ₀ := rawLaw C.frame D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction p
  have hChart : ∀y,E y=V0808ClosedNativeChart.slice C t y := he
  have hMap : μ₀.map (V0808ClosedNativeChart.slice C t)=μ := by
    change μ₀.map (V0808ClosedNativeChart.slice C t)=μ₀.map E
    rw [funext hChart]
  have hf : f D E p=obs E (raw k (V0808MixedT4NativeQ.column D p)) := by
    unfold f
    rw [max_eq_right hp]
  have hRate :
      literal D.C D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction e (t,p)=
        ∫ y,∑ i : Fin d,post Q L' B (fun y=>adv (joint C) E t y-B y)
          (positionDir i) 0 (spareDir α i) 0 y ∂μ := by
    let W : D.Ambient→ℝ := fun y=>
      Real.log (obs E (raw k (V0808MixedT4NativeQ.column D p)) y)-Real.log (Q y)
    change (∫ y,∑ i : Fin d,post Q W B (fun y=>adv (joint C) E t y-B y)
      (positionDir i) 0 (spareDir α i) 0 y ∂μ₀.map (V0808ClosedNativeChart.slice C t))=_
    have hLog : L'=W := by
      unfold L' W
      rw [hf]
    rw [hMap,hLog]
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual C ht D.root E he
  have hf' : rp.fullDensity=f D E p := original_f D hξ hpaths hp E hE hEi rp
  have hρ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hQP : ∀ y,0<Q y := (reference_density D.reference hρ (t • R.adjoint)).2.2
  have hL : L'=L D E t p := by
    funext y
    change Real.log (f D E p y)-Real.log (Q y)=Real.log (f D E p y/Q y)
    rw [←hf']
    exact (Real.log_div (rp.fullPos y).ne' (hQP y).ne').symm
  have h90 : 90≤C.A := by have := C.hA; omega
  have hSmooth := VisitInitialScheduledForceSmooth.actual_force_rows h90 C.k16 rfl C.cut C.hk C.hsc
    C.hU C.hlip C.x₀ C.hmode
  have hVel : (fun y=>adv (joint C) E t y-B y)=V := by
    funext y
    have hj : joint C=chartT C.frame C.p1 R := rfl
    rw [hj,adv,chart_velocity C.frame C.p1 hSmooth R t]
    apply Prod.ext
    · exact sub_zero _
    · change -R (fitted C.frame C.p1 t (E.symm y).1 (R.adjoint (E.symm y).2))-
        R (gradient (logDensity D.reference (1-t^2)) (VisitInitialReferencePDE.center R t y))
      =R (delta D E t y)
      rw [delta_literal D ht E y,map_sub,map_neg] ; rfl
  have hPoint (y : D.Ambient) :
      (∑ i : Fin d,post Q L' B (fun y=>adv (joint C) E t y-B y)
          (positionDir i) 0 (spareDir α i) 0 y)=A y+U y := by
    rw [hVel,hL]
    have hPure :
        (∑ i : Fin d,(purePart (L D E t p) Q V
          (positionDir i) 0 (spareDir α i) 0 y-extra (L D E t p) B (positionDir i) (spareDir α i) y))=A y := by
      have hPin : L D E t p=(fun w=>Real.log (obs E (raw k (V0808MixedT4NativeQ.column D p)) w/Q w)) := by
        funext w
        change Real.log (f D E p w/Q w)=_
        rw [hf]
      have hD : delta D E t=(fun w=> -fitted C.frame C.p1 t (E.symm w).1 (R.adjoint (E.symm w).2)
          -gradient (logDensity D.reference (1-t^2))
             (VisitTranslatedReferenceHessian.center (t • R.adjoint) w)) := by
        funext w
        exact delta_literal D ht E w
      rw [hPin]
      unfold V
      rw [hD] ; rfl
    have hMix :
        (∑ i : Fin d,(bil (L D E t p) V (positionDir i) (spareDir α i) y+
          bil (L D E t p) V (spareDir α i) (positionDir i) y))=U y := by
      have hNative := V0808TimeMixedNativeTrace.actual D hξ hpaths ht hp E he rp y
      let v (i : Fin d) := std (I:=Fin d) i
      have hPos (i : Fin d) : ((v i,0):D.Ambient)=positionDir i := by
        unfold v
        rw [std_eq] ; rfl
      have hSp (i : Fin d) :
          α • VisitNativeTraceRead.atom D.spare (v i)=spareDir α i := by
        unfold v
        rw [std_eq] ; rfl
      change (∑ i : Fin d,(bil (L D E t p) V (v i,0) (α • VisitNativeTraceRead.atom D.spare (v i)) y+
        bil (L D E t p) V (α • VisitNativeTraceRead.atom D.spare (v i)) (v i,0) y))=U y at hNative
      simpa only [hPos,hSp] using hNative
    rw [←hPure,←hMix,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold post
    ring
  have hU : Integrable U μ := ((integrable_map_measure hM.aestronglyMeasurable
    (split_meas D).aemeasurable).mp hM).div_const _
  rw [hRate,show (fun y=>∑ i : Fin d,post Q L' B (fun y=>adv (joint C) E t y-B y)
      (positionDir i) 0 (spareDir α i) 0 y)=(fun y=>A y+U y) from funext hPoint,integral_add hA hU]
  congr 1
  change (∫ y,M (split D.spare y)/spareVariance D.retainedMass p ∂μ)=_
  rw [integral_div,integral_map (split_meas D).aemeasurable hM.aestronglyMeasurable]

end
end ColdStartV13.V0808TimeOriginalRateSplit
#assert_standard_axioms ColdStartV13.V0808TimeOriginalRateSplit.actual
