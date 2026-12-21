import ColdStartV13.VisitStackAuxiliaryBPActualLocalRawPull
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepRead

namespace ColdStartV13.VisitStackAuxiliaryBPActualLocalOriginal
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The compact coefficient marks are placed on the original padded
tagged sample, with its actual sample length and reduced coefficients.
All readout premises in the raw-score attachment are now literal
computed identities, not independent choices of a test or score. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (term : Bool) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {p : ℝ} (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let s := sampleLength (1/16) g₁ g₂
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let eqn := paddedRows_length C.p (h+1) (VisitStackAuxiliaryFullLabels.size C.p h) g₁ g₂
    let R := fun j=>reduceAt ζ' (j.cast eqn)
    let η : Fin (physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h)→ℝ :=
      fun j=>reduced (paddedCoeff C.p (h+1) (VisitStackAuxiliaryFullLabels.size C.p h) g₁ g₂) R (j.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) (precisionGain p)
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let I := select (p:=C.p) (h:=h)
    Matches C hr.1 hr.2 term (u i a) θ →
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      ‖VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term (rel J k b)
        (pack (E (x,keep I y')))‖^2=
        ∑ q : Option Bool×Fin d,(residual (Λ.condKernel x) β e
          (nativeBare C u i a term .lag x q) (localN C u x i a term .lag q) y)^2 := by
  intro hA s ζ' eqn R η b hLaw i a hr β e I hθ
  let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
  have hE : e'=full β (retained C.p (h+1) ζ' s) := by
    have aux {H₀ : ℕ} (H' : H₀=h+1) (ζ₀ : Reduction C.p H₀) :
        ((congrArg (fun j=>Total C.p j+1) H') ▸ full β (retained C.p H₀ ζ₀ s) :
          Fin (Total C.p (h+1)+1)→ℝ)=full β (retained C.p (h+1) (H' ▸ ζ₀) s) := by
      subst H₀
      rfl
    exact aux H ζ
  have hColumn : e' ∘ I=fun j=>β*b j := by
    rw [hE]
    exact VisitStackAuxiliaryCompactColumnPoint.actual C.p1 ζ' g₁ g₂ hp
  have hRead (y : ArraySpace (Total C.p (h+1)+1) d) :
      normalizedRead β e' y=(lift (d:=d) b).adjoint (keep I y) := by
    rw [hE]
    exact VisitStackAuxiliaryCoefficientKeepRead.actual C.p1 ζ' g₁ g₂ hp y
  exact VisitStackAuxiliaryBPActualLocalRawPull.actual C H w u term Λ J hJ ζ s hp
    g₁ g₂ θ E b k hk hkP hLaw hθ hColumn hRead

end
end ColdStartV13.VisitStackAuxiliaryBPActualLocalOriginal
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualLocalOriginal.actual
