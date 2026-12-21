import ColdStartV13.V0806ObservedLocalCore
import ColdStartV13.V0806OutputMarkedCoordinates
import ColdStartV13.VisitStackAuxiliaryFixedLengthMarks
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

open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)

theorem physical_disk (C : Data d) (term : Bool) :
    (VisitLocalLagTableEnergy.gain term C.q)^2+(0:ℝ)^2<1 := by
  cases term
  · norm_num [VisitLocalLagTableEnergy.gain]
  · have hw := VisitCoefficientConcreteMatrices.gain_range C
    simp only [VisitLocalLagTableEnergy.gain,ite_true]
    norm_num1
    nlinarith [mul_pos (sub_pos.mpr hw.2) (by linarith [hw.1] : 0<1+VisitShift.endpoint (C.q^2))]

/-- Physical output at every clock time, including non-grid clock times
with the nonzero endpoint gain. Both sides are on the same old history;
only the two labelled coordinates of this row are tested. -/
theorem physical (C : Data d) (H : C.H=h+1) (w : N C.p h) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (g₁ g₂ : ℝ)
    (u : C.ClockChoice) (term : Bool) (θ : X→B≃ᵐB)
    (E : S C≃S C) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let c := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let g := VisitLocalLagTableEnergy.gain term C.q
    let F := cost C w g₁ g₂ g 0 E θ (rel J k c)
    Matches C hr.1 hr.2 term (u i a) θ →
    Measurable F ∧ (∫⁻y,F y ∂observed Λ ζ s p H E)=
      ∫⁻x,VisitCoefficientLocalEndpoint.energy C u i a term .lag Λ ζ 1 s x p ∂Λ.fst := by
  intro i a hr c g F hθ
  have hh : h≤C.k := by have hH : C.H≤C.k := Nat.div_le_self _ _; omega
  obtain ⟨hθF,hθI⟩ := fitted C w (times term (u i a)) θ hθ
  have hMeas := measurable_cost C hh w g₁ g₂ g 0 (physical_disk C term) E hI θ
    (rel J k c) (VisitStackAuxiliaryBPActualLocalContinuous.raw J hJ k hk hkP c) hθF hθI
  refine ⟨hMeas,?_⟩
  rw [VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral Λ ζ s p H E hE.measurable F hMeas]
  have hPt := VisitStackAuxiliaryFixedLengthLocalMark.actual C H w u term Λ J (hJ.of_le (by norm_num)) ζ hs hp g₁ g₂ θ E
    k hk hkP hLaw hθ
  have hOne : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s :=
    funext (fun j=>by simp only [localRetained,one_mul,ite_self])
  simp only [VisitCoefficientLocalEndpoint.energy,energyAt,hOne]
  apply lintegral_congr_ae
  filter_upwards [hPt] with x hx
  apply lintegral_congr
  intro y
  exact (V0806OutputMarkedCoordinates.actual C w g₁ g₂ term E θ (rel J k c) (take H (x,y))).trans
    (congrArg ENNReal.ofReal (hx y))

#print axioms physical
end
end ColdStartV13.V0806SignedLocalObserved
#assert_standard_axioms ColdStartV13.V0806SignedLocalObserved.physical
