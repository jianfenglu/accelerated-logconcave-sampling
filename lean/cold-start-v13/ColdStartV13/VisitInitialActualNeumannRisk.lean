import ColdStartV13.VisitInitialRawContractionRisk
import ColdStartV13.VisitInitialOperationalNeumannBound
import ColdStartV13.VisitInitialNeumannDyadic
import ColdStartV13.VisitInitialActualTestedExpectation

namespace ColdStartV13.VisitInitialActualNeumannRisk
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitInitialRawContractionRisk ColdStartV13.VisitInitialOperationalNeumannBound
open ColdStartV13.VisitInitialNeumannDyadic ColdStartV13.VisitInitialActualTestedExpectation
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialPhysicalCotangent
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.Precision ColdStartV13.GibbsCurvature
open scoped ENNReal BigOperators RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1000000
variable {d : ℕ}
local notation "X" => Space d
local notation "e" => EuclideanSpace.basisFun (Fin d) ℝ

def actualTail {m : ℕ} {q L : ℝ} (F : Frame m q L X) (t : ℝ)
    (D : X→X≃X) (x z : X) (N : ℕ) : X→L[ℝ]X :=
  rootK F t D x z-neumannPrefix (fderiv ℝ (B F t x) z-1)
    (fderiv ℝ (fun a=>B F t a z) x) N

/-- Quantitative true initial remainder on the original raw tagged
array, not a variation of the law with t. The dimension and p bounds
are exactly those of the manuscript analysis window. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (hDim : d≤(2:ℕ)^(bits A K s))
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (hpMax : p≤100*(bits A K s:ℝ)+10)
    (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    ∃ D : X→X≃X, (∀ x z,D x z=B F t x z) ∧
      (∫⁻ y,ENNReal.ofReal |∑i : Fin d,⟪e i,sourceQ Λ p (rawRead b y)
        (actualTail F t D y.1 (R.adjoint y.2) (bits A K s) (e i))⟫_ℝ| ∂μ)≤
          ENNReal.ofReal ((ε₀ A K)^4) := by
  intro F n R b μ Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let m := s*A
  let N := bits A K s
  have hm : 1≤m := (scheduled_row_inputs hA hK hdy hCut).1
  have hN : 12≤N := by
    change 12≤K^2*(s*A)
    exact (show 12≤K^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hm)
  have hT : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨D,hD,_,hDS,hDI⟩ := actual_initial_momentum_diffeomorphism_three
    (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t) hT
  have hB (x z : X) : D x z=B F t x z := (hD x z).trans (initial_is_b F hm t x z)
  have hJ (x z : X) : ‖actualTail F t D x z N‖≤2*(1/256:ℝ)^N := by
    let Jinv := fderiv ℝ (D x).symm ((D x) z)
    let S := fderiv ℝ (B F t x) z-1
    let W := fderiv ℝ (fun y=>B F t y z) x
    have ha : Differentiable ℝ (D x) :=
      (hDS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have hb : Differentiable ℝ (D x).symm :=
      (hDI.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have hE : 1+S=fderiv ℝ (D x) z := by
      rw [funext (hB x)]
      dsimp only [S]
      abel
    obtain ⟨hRight,hLeft⟩ := pointwise_inverse (D x) ha hb z
    have hcap := actual_blocks_small hA hK hdy hCut hk hSC hU hLip x₀ hmode t ht x z
    have hL : Jinv*(1+S)=1 := by rw [hE]; exact hLeft
    have hR : (1+S)*Jinv=1 := by rw [hE]; exact hRight
    exact full_tail Jinv S W N (by omega) hL hR hcap.1 (hcap.2.trans (by norm_num))
  obtain ⟨k,hkC,hkP,hKlaw,hRaw,_,_⟩ := VisitInitialRawMarkDerivative.actual F depth hξ
    history jstep H nw time hm g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hm g₁ g₂ ζ hζ₀ hζ₁ hp
  refine ⟨D,hB,?_⟩
  refine (raw_contraction_risk Λ μ b hb k hkC hkP hp hKlaw hRaw
    (fun y=>actualTail F t D y.1 (R.adjoint y.2) N)
    (2*(1/256:ℝ)^N) (by positivity) (fun y=>hJ y.1 (R.adjoint y.2))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [ε₀_dyadic hK hdy]
  calc
    _ = 2*(1/256:ℝ)^N*(3*p*d) := by ring
    _ ≤ _ := inverse_tail hN hDim (by linarith) hpMax

#print axioms actual
end
end ColdStartV13.VisitInitialActualNeumannRisk
