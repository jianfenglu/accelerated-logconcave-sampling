import ColdStartV13.VisitInitialTypedPrefixCancellation
import ColdStartV13.VisitInitialScheduledForceSmooth

namespace ColdStartV13.VisitInitialRawPrefixCancellation
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialTypedPrefixCancellation ColdStartV13.VisitInitialOperationalNeumannBound
open ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitInitialSourceQIntegrable ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitNativeObservedMoment
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)

/-- The actual finite Neumann prefix vanishes under the same raw
padded tagged law, after taking whole-array expectation, at the
original half-clock inclusive of all exact Fejér nodes. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (spareCompletion (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    signedFejer (s*A) (fun (t : ℝ)=>∫ (y : State d (n+1)),contraction (sourceQ Λ p (rawRead b y)) (neumannPrefix
      (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
      (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1) (Precision.bits A K s)) ∂μ)=0 := by
  intro F n R Λ b μ
  let M := State d (n+1)
  let N := Precision.bits A K s
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  have hm := (scheduled_row_inputs hA hK hdy hCut).1
  have hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius (s*A) j)) :=
    actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  obtain ⟨Q,hQ,hQi,hQQ⟩ := VisitInitialSourceQIntegrable.actual F depth hξ history
    jstep H nw time hm g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hz (y : M) : R.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 i=(readBlock (0:Fin (n+1)) y.2) i
    rw [basis_adjoint]
    rfl
  have hI : HasMoment μ := actual_raw_moment F depth hξ history jstep H nw time hm
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : IsFiniteMeasure μ := finite_of_moment hI
  have hCap (u : ℝ×M) (ht : u.1∈Icc (0:ℝ) (1/2)) :
      ‖rawS F u‖≤1 ∧ ‖rawD F u‖≤1 := by
    have hc := actual_blocks_small hA hK hdy hCut hk hSC hU hLip x₀ hmode
      u.1 ht u.2.1 (readBlock (0:Fin (n+1)) u.2.2)
    exact ⟨hc.1.trans (by norm_num),hc.2.trans (by norm_num)⟩
  have H := clock_prefix F hm hF N (scheduled_prefix_length hA hK hdy hCut)
    Λ (by linarith : 0<p) b μ Q hQ hQi hQQ hCap
  simpa only [hz,rawS,rawD,rawReadRoot] using H

#print axioms actual
end
end ColdStartV13.VisitInitialRawPrefixCancellation
