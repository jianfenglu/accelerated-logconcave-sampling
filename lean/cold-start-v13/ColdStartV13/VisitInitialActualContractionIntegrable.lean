import ColdStartV13.VisitInitialRawPrefixCancellation
import ColdStartV13.VisitInitialCompactTailContinuity
import ColdStartV13.VisitInitialCanonicalActualRisk

namespace ColdStartV13.VisitInitialActualContractionIntegrable
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialActualSignedPrefix ColdStartV13.VisitInitialOperationalNeumannBound
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialActualTestedExpectation ColdStartV13.VisitInitialActualNeumannRisk
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitInitialTypedPrefixCancellation ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitInitialRawPrefixCancellation ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitInitialScheduledForceSmooth
open ColdStartV13.VisitInitialCompactTailContinuity ColdStartV13.VisitInitialSourceQIntegrable
open ColdStartV13.Precision
open scoped RealInnerProductSpace BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {d : ℕ}
local notation "X" => Space d

/-- The original canonical inverse-position contraction already checked
in the signed risk proof is genuinely integrable on each real raw law,
and its entire physical time expectation is integrable. Exposing the
earlier proof's existing compact family uses no new numerical parameter. -/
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
    let G := fun t (y : State d (n+1))=>contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK
      (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
      (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1))
    (∀t∈Icc (0:ℝ) (1/2),Integrable (G t) μ) ∧
      IntervalIntegrable (fun t=>∫ y,G t y ∂μ) volume 0 (1/2) := by
  intro F n R Λ b μ G
  let M := State d (n+1)
  let N := Precision.bits A K s
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  have hm := (scheduled_row_inputs hA hK hdy hCut).1
  have hF : ∀j,ContDiff ℝ 3 (F.force (rootRadius (s*A) j)) :=
    actual_force_rows hA hK hdy hCut hk hSC hU hLip x₀ hmode
  obtain ⟨Q,hQ,hQi,hQQ⟩ := VisitInitialSourceQIntegrable.actual F depth hξ history
    jstep H nw time hm g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  change ∀ᵐ y : M ∂μ,Q y=sourceQ Λ p (rawRead b y) at hQQ
  let S := fun y : ℝ×M=>fderiv ℝ (B F y.1 y.2.1) (R.adjoint y.2.2)-1
  let D := fun y : ℝ×M=>fderiv ℝ (fun x=>B F y.1 x (R.adjoint y.2.2)) y.2.1
  have hz (y : M) : R.adjoint y.2=readBlock (0:Fin (n+1)) y.2 := by
    ext i
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 i=(readBlock (0:Fin (n+1)) y.2) i
    rw [basis_adjoint]
    rfl
  obtain ⟨hS₀,hD₀⟩ := raw_blocks_continuous (n:=n) F hm hF
  have hS : Continuous S := by
    have he : S=rawS F := by funext u; simp only [S,rawS,rawReadRoot,hz]
    exact he.symm ▸ hS₀
  have hD : Continuous D := by
    have he : D=rawD F := by funext u; simp only [D,rawD,rawReadRoot,hz]
    exact he.symm ▸ hD₀
  have hCap (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) (y : M) : ‖S (t,y)‖≤(1/256:ℝ) ∧ ‖D (t,y)‖≤1 := by
    have h := actual_blocks_small hA hK hdy hCut hk hSC hU hLip x₀ hmode
      t ht y.1 (R.adjoint y.2)
    exact ⟨h.1,h.2.trans (by norm_num)⟩
  let whole := fun t y=>contraction (Q y) (canonicalRootK (S (t,y)) (D (t,y)))
  have hi := actualK_on μ Q S D N hQ hQi hS hD hCap
  have hEQ (t : ℝ) : whole t=ᵐ[μ] G t := by
    filter_upwards [hQQ] with y hy
    change contraction (Q y) (canonicalRootK (S (t,y)) (D (t,y)))=
      contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK (S (t,y)) (D (t,y)))
    rw [hy]
  have hInt (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) : Integrable (G t) μ :=
    (hi.1.2 t ht).congr (hEQ t)
  have hC : ContinuousOn (fun t=>∫ y,G t y ∂μ) (Icc (0:ℝ) (1/2)) :=
    hi.1.1.congr (fun t _=>(integral_congr_ae (hEQ t)).symm)
  exact ⟨hInt,hC.intervalIntegrable_of_Icc (by norm_num)⟩

#print axioms actual
end
end ColdStartV13.VisitInitialActualContractionIntegrable
