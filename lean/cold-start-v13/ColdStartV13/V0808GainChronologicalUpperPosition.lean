import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarUpperPositionFull
import ColdStartV13.V0808GainBookPairedSignedNativeOmegaAv
import ColdStartV13.V0808GainChronologicalSideFrames

/-! Original chronological upper position payment. The old position
square is derived from the actual old Fisher theorem on the native
observed measure. The other summand is exactly the position defect
retained in the paired Book tariff. There is no upper-square premise. -/
namespace ColdStartV13.V0808GainChronologicalUpperPosition
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitPositionMixedScore (posScore posScore_eq_gradient)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.V0808GainUpperSideThinLog (conditionalLog)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap fibreMap_derivative)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.ComparisonPhysicalDraws (readBlock frozenImpulse)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.V0808OldPositionFisher (potential)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open private add_price from ColdStartV13.V0808GainStarUpperPositionFull
open scoped ENNReal ContDiff
noncomputable section
variable {d h n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

/-- The side upper position score reads exactly the whole native
relative position gradient at its own affine rejoin. -/
theorem read (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A n→L[ℝ]X) (j : Fin n) (hD : ∀u,D (atom j u).2=0)
    (a : A n) (ha : readBlock j a=0)
    (f : S n→ℝ) (hf : ∀x,0<f x) (hM : 0<sideTotal j a f)
    (κ : Kernel X X) (B : X→ℝ) (b : ℝ) :
    let U := VisitRetainedLikelihoodBridge.relativeJointLog κ B b
    let L := fun x=>Real.log (f x/ref P r D x)
    Function.uncurry U=conditionalLog P r D j a f (sideTotal j a f) →
    Differentiable ℝ L →
    ∀z,upperPositionScore U z.1 z.2=dx (fderiv ℝ L (fibreMap j a z)) := by
  intro U L hU hL z
  have hEq := V0808GainUpperSideThinLog.log_eq P hr D j hD a ha f hf hM
  have hA : DifferentiableAt ℝ (Function.uncurry U) z := by
    rw [hU,hEq]
    exact ((((hL _).hasFDerivAt.comp z (fibreMap_derivative j a z)).add_const _).differentiableAt)
  change gradient (fun x=>Function.uncurry U (x,z.2)) z.1 = _
  rw [←posScore_eq_gradient (Function.uncurry U) z hA,hU]
  change (toDual ℝ X).symm ((fderiv ℝ (conditionalLog P r D j a f (sideTotal j a f)) z).comp
    (inl ℝ X X))=_
  unfold dx
  congr 1
  ext x
  change fderiv ℝ (conditionalLog P r D j a f (sideTotal j a f)) z (x,0) =
    fderiv ℝ L (fibreMap j a z) (x,0)
  refine (V0808GainUpperSideThinLog.derivative P hr D j hD a ha f hf hM z (x,0) (hL _)).trans ?_
  change fderiv ℝ L (fibreMap j a z) (x,(atom j (0:X)).2)=fderiv ℝ L (fibreMap j a z) (x,0)
  simp only [map_zero,Prod.snd_zero]

/-- Fixed original observation: the precise old Fisher cost plus the
same Book defect square, with no upper score estimate among the inputs. -/
theorem fixed (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (ζ : Reduction C.p C.H) {s p r : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (D : A (M C.p h)→L[ℝ]X) (E : S (M C.p h)≃S (M C.p h))
    (hE : Continuous E) (hI : Continuous E.symm) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let U := fun y=>Real.log (obs E (raw (k p) b) y/ref (prior C) r D y)
    let U₀ := rawLog (prior C) (raw (k p) b)
    let Γ := observed Λ ζ s p H E
    (∫⁻y,ENNReal.ofReal (‖dx (fderiv ℝ U y)‖^2) ∂Γ)≤
      2*(ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1)
        (pastLengths (step+1) history))+
        (∫⁻y,ENNReal.ofReal (‖dx (fderiv ℝ U y-fderiv ℝ U₀ (E.symm y))‖^2) ∂Γ)) := by
  intro Λ ℓ P k b U U₀ Γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  obtain ⟨hk,hkp,hLaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 p hp
  have hR := V0808GainRawHighPosition.paid C H h ξ history step ζ hs hp E hE hI (k p) hk hkp hLaw
  have hPay := add_price Γ (fun y=>dx (fderiv ℝ U y))
    (fun y=>dx (fderiv ℝ U₀ (E.symm y))) hR.1 hR.2
  have hSub (y : S (M C.p h)) :
      dx (fderiv ℝ U y)-dx (fderiv ℝ U₀ (E.symm y))=
        dx (fderiv ℝ U y-fderiv ℝ U₀ (E.symm y)) := by
    unfold dx
    rw [sub_comp,map_sub]
  simp_rw [hSub] at hPay
  exact hPay

end
end ColdStartV13.V0808GainChronologicalUpperPosition
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperPosition.read
#assert_standard_axioms ColdStartV13.V0808GainChronologicalUpperPosition.fixed
