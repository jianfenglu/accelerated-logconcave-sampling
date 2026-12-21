import ColdStartV13.VisitTerminalRoughBPRawDensity
import ColdStartV13.VisitStackAuxiliaryBPReindex
import ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw

namespace ColdStartV13.VisitStackAuxiliaryBPActualUpperDensity
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitObservedPhaseWhite
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 420000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The very same positive finite-precision likelihood selected
for both raw Fisher and the actual root/local priced views gives
the actual native upper density. The observable is literal hi,
not a law chosen after differentiating the density. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    {m : ℕ} (e : (paddedRows grid H nw g₁ g₂).length=m)
    (C : State d (m+1)≃State d (m+1)) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last m) (C x)=peek (Fin.last m) x)
    (hT : ∀x w,C (x+atom (Fin.last m) w)=C x+atom (Fin.last m) w) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    let β := precisionGain p
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff grid H nw g₁ g₂) ζ (i.cast e.symm)
    let b := observedColumn (spareCompletion η) (Fin.last m) β
    let μ := (reindex (congrArg (·+1) e) (inputLaw F depth ξ hist step H nw time g₁ g₂ paths ζ)).map C
    let O := hi (fun x : State d (m+1)=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let fraw := raw k b
    let g := obs C fraw
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)
      = densityLaw (stdGaussian (Joint X)) k →
    ContDiff ℝ 2 fraw ∧ (∀x,0<fraw x) ∧
      ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧
      (μ.prod (stdGaussian X)).map O=(densityLaw (vol d (m+1)) g).map pack := by
  intro Λ β η b μ O fraw g hLaw
  let Γ := reindex (congrArg (·+1) e) (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p)
  have hΓ := VisitTerminalRoughBPRawDensity.actual F depth ξ hist step H nw time
    hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp k hk e hLaw
  have hPush := VisitStackAuxiliaryBPReindex.actual F depth ξ hist step H nw time
    g₁ g₂ paths ζ p e C hC.continuous hS hT
  obtain ⟨lawG,hgC,hgP⟩ := VisitStackAuxiliaryBPPackedDensityLaw.upper Γ b k hk hkP hΓ C hC hI
  obtain ⟨hfraw,hfrawP⟩ := raw_jets k hk hkP b
  exact ⟨hfraw,hfrawP,hgC,hgP,hPush.trans (congrArg (fun V=>V.map pack) lawG)⟩

end
end ColdStartV13.VisitStackAuxiliaryBPActualUpperDensity
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualUpperDensity.actual
