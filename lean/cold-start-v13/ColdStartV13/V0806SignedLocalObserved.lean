import ColdStartV13.V0806ObservedLocalCore
import ColdStartV13.V0806SignedLocalIdentity
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackBookLagAssembly

namespace ColdStartV13.V0806SignedLocalObserved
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
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (insertPair)
open ColdStartV13.VisitStackActualGainLag (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take observed)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (wide_ports)
open ColdStartV13.VisitStackAuxiliaryBareGridPoint (pairG₁ pairG₂ pairTimes)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG rayPath)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitStackBookSourceSmooth (pair_regular)
open ColdStartV13.VisitStackMarkContinuity (mark_joint pairPaid_continuous)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity
local notation "S" C:max => State d (M (Data.p C) h)

/-- The original observed-chart local lag at an auxiliary grid node,
or at zero gain, has precisely the checked retained coefficient energy.
The true incoming score, including its pair-port contraction, is used. -/
theorem at_precision (C : Data d) (H : C.H=h+1) (w : N C.p h) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (g₁ g₂ : ℝ)
    (index : Option (Cube C.p)) (u : Times) (θ : X→B≃ᵐB)
    (E : S C≃S C) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let c := column (H ▸ ζ : Reduction C.p (h+1)) s p
    (∀x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes u index) x z) →
    (∫⁻y,cost C w g₁ g₂ (pairG₁ C.q index) (pairG₂ C.q C.L index) E θ (rel J k c) y ∂observed Λ ζ s p H E)=
      ∫⁻x,VisitStackAuxiliaryGridOmega.energy C i a Λ ζ index u θ 1 s x p ∂Λ.fst := by
  intro i a l hr c hθ
  have hh : h≤C.k := by have hH : C.H≤C.k := Nat.div_le_self _ _; omega
  obtain ⟨hθF,hθI⟩ := fitted C w (pairTimes u index) θ hθ
  have hG := measurable_cost C hh w g₁ g₂ _ _ (VisitStackAuxiliaryBareGridPoint.pair_disk C index) E hI θ
    (rel J k c) (VisitStackAuxiliaryBPActualLocalContinuous.raw J hJ k hk hkP c) hθF hθI
  rw [VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral Λ ζ s p H E hE.measurable _ hG]
  have h := at_input C H w Λ J (hJ.of_le (by norm_num)) ζ hs hp g₁ g₂
    (pairG₁ C.q index) (pairG₂ C.q C.L index) θ E k hk hkP hLaw
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [←V0806SignedLocalMark.energy_eq C i a Λ ζ index u θ hθ 1 s x hp]
  have hvec : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s :=
    funext (fun j=>by simp only [localRetained,one_mul,ite_self])
  unfold V0806SignedLocalMark.markEnergy
  simp only [hvec]
  exact lintegral_congr (fun y=>hx y)


end
end ColdStartV13.V0806SignedLocalObserved
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.at_precision
