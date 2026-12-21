import ColdStartV13.VisitScheduledPhysicalScore
import ColdStartV13.VisitFreshLiteralPair
import ColdStartV13.VisitNearIdentityClockDiffeo
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitStackLocalRawBank
open ColdStartV13.VisitScheduledPhysicalScore
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshLocalRows
open scoped ContDiff
noncomputable section

open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
/-- Raw forward first and second tested banks of the literal local
W/G fitted reads, at an arbitrary actual cubic clock and real scale.
The scale r stays in the price rather than being replaced by its
smallest allowed value. -/
theorem actual_local_raw_banks {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) (u : Times) (b : Bool) (Z : VisitLocalAugmentedReadoutJets.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalReadRows F hr hr1 x (pairWeights p r q L u)
    let H := fun w=>∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun w=>Real.sqrt (blockReference (fun v=>H v/a) w)
    let P := includeBlock (some b) ∘ (fun z=>Y z (.inr b))
    ContDiff ℝ ω P ∧
      (∀ n,n≤2→Bound (rawBank (fderiv ℝ P) Z n) Wt (priceC q*(a*r)) (priceC q*(a*r))) := by
  intro p a q L F μ R Y H Wt P
  let w := pairWeights p r q L u
  have hh := scheduled_row_inputs hB hK hdy hCut
  have hw := pair_weights_le hr hr1 F.q_pos F.q_ceil F.L_floor hh.2.2.2.2.1 hh.2.2.2.2.2.1 u
  have hsource {n : ℕ} (hn : 0<n) := scheduled_arbitrary_read_rows_jets hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode x w hw Z (some b) hn
  let g := fun y=>Y y (.inr b)
  have hg : ContDiff ℝ ω g := contDiff_pi.mp (hsource (n:=1) (by decide)).1 (.inr b)
  refine ⟨(includeBlock (ι:=Fin d) (some b)).contDiff.comp hg,?_⟩
  intro n hn
  obtain ⟨_,hs⟩ := hsource (n:=n+1) (by omega)
  let σ := r*(q^2/2)
  let C := a*rowBound p q*(16*r)^(n+1)*σ/σ^(n+1)
  let c := ((n+1).factorial:ℝ)*C
  have he : (fun v => Y v (.inr b) -
        affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v)=g := by
    funext v
    simp [g,affineRead,scalarRead,affineBlocks,affineOffset]
  have hrow := hs.2 (.inr b)
  dsimp only at hrow
  rw [he] at hrow
  have hnrm : allSplits (coeffTensor (jet P Z (n+1))) C ∧
      allTests (coeffTensor (jet P Z (n+1))) (fun _ w=>Wt w) C := by
    rw [show P=includeBlock (some b) ∘ g from rfl,lifted_output_coeffTensor (some b) g hg]
    exact hrow
  have hraw : iteratedFDeriv ℝ (n+1) P Z = ((n+1).factorial:ℝ) • jet P Z (n+1) := by
    rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ) ≠ 0),one_smul]
  have hcap : c≤priceC q*(a*r) := by
    refine (le_add_of_nonneg_right (show 0≤c by
      have ha : 0<a := Precision.a_pos (by omega)
      have hq : 0<q := F.q_pos
      have hb : 0≤rowBound p q := by unfold rowBound; positivity
      dsimp only [c,C,σ]
      positivity)).trans ?_
    exact local_raw_cap hB hK hdy hCut hr hr1 hn
  rw [ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv]
  apply ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) _ hcap hcap
  apply bound_endpointTensor
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).1
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).2

end
end ColdStartV13.VisitStackLocalRawBank
#print axioms ColdStartV13.VisitStackLocalRawBank.actual_local_raw_banks
