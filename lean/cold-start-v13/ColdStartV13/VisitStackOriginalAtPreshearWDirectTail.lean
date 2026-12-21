import ColdStartV13.VisitStackOriginalAtPreshearWRoughBundle
import ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail

namespace ColdStartV13.VisitStackOriginalAtPreshearWDirectTail
open Set MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Original selected chart and rough finite-p bound on its literal W
through p⋆+6, without a supplied operator/Hessian geometry premise. -/
theorem actual (D : Data d) (g₁ g₂ : ℝ) :
    let h := D.H-1
    let S := State d (M D.p h)
    ∀ (H : D.H=h+1)
      (C : S≃S) (E₀ : B D.p h d≃B D.p h d)
      (_hChart : C=native (E₀.trans (shearPack (1/2))))
      (_hE : ContDiff ℝ 1 (native E₀)) (_hI : Continuous (native E₀).symm),
    (∀x : S,(C x).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d x))) →
    (∀x : S,(C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x)) →
    (∀x : S,∀w : N D.p h,
      (peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
        actualLocalReadout D.frame g₁ g₂ w.val zeroGain (draw g₁ g₂ (pack D.p h d x))) →
    ∀ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
      (_hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
      (ζ : Reduction D.p D.H) {s p : ℝ},
      s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint D.L+6→
      ∀ (k : Joint X→ℝ), ContDiff ℝ 2 k→(∀ w,0<k w)→
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k→
      ∀ v : Fin (M D.p h)→ℝ, (∑i,(v i)^2≤4) →
      let b := column (H ▸ ζ : Reduction D.p (h+1)) s p
      let K := ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal)
      (∫⁻y,cost (native E₀) v b k p y ∂observed Λ ζ s p H (native E₀))≤
        ENNReal.ofReal ((D.q⁻¹)^96)*K := by
  intro h S H C E₀ hChart hE hI hY hZ hRows Λ hΛ ν hν hKL ζ s p hs hp hpTop
    k hk hkP hLaw v hv
  have hGeom := VisitStackOriginalAtPreshearWRough.actual D g₁ g₂ C E₀
    hChart hE.differentiable_one hY hZ hRows
  exact VisitStackAuxiliaryFixedLengthWDirectTail.actual D H Λ ν hKL ζ hs hp hpTop
    (native E₀) hE.continuous hI k hk hkP hLaw v hv hGeom

end
end ColdStartV13.VisitStackOriginalAtPreshearWDirectTail
#print axioms ColdStartV13.VisitStackOriginalAtPreshearWDirectTail.actual
