import ColdStartV13.VisitStackOriginalInitialScore
import ColdStartV13.VisitScaledInitialStack
import ColdStartV13.VisitStackScheduleNativeProbe

namespace ColdStartV13.VisitStackOriginalInitialGeometry
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitFreshRootHigher
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitScaledInitialStack
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackNativeReferenceWitness (of_fibres)
open ColdStartV13.VisitStackThermalProgram (Thermal)
open scoped NNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Preserve the native discriminated root fibre, reference Book and
quantitative primitive in a single construction at every original time.
At t=0 the actual latent fibre is the same formula, not inferred
from equality of point positions after multiplication by t. -/
theorem actual {A K s depth : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2))
    (ν : Measure X) [IsProbabilityMeasure ν] :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    ∃ (b : X×X→X) (e : Tape X 0≃Tape X 0) (j : Fin 1→Tape X 0→ℝ),
      let P : Program X 0 := .root t b
      Realized F (scheduled_row_inputs hA hK hdy hCut).1 .root P ∧
      KnownFibres P ∧ smooth 3 P ∧ weightsOk (scaled .root P) ∧
      smallBlocks (rowPrice A K hK) (scaled .root P) ∧ mixedBlocks (rowPrice A K hK) .root P ∧
      Book ν .root P (Real.sqrt (1-t^2)) e j ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀ y,e y=VisitStackScaledPath.chart P y) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d),
        rootReadout F g₁ g₂ (2*t) z=
          z.1.1+t • (e (z.1.1,comparisonZ g₁ g₂ z)).2) := by
  intro F
  let hp := (scheduled_row_inputs hA hK hdy hCut).1
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨θ,hθ,hTrace,hθC,hθI,_,_⟩ :=
    actual_initial_momentum_diffeomorphism_three_price (depth:=depth)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t) hv
  let b := fun y : X×X=>θ y.1 y.2
  let P : Program X 0 := .root t b
  have hFib : KnownFibres P := .root t b θ (fun _=>rfl) hθC hθI
  have hvEq : 2*t/2=t := by ring
  have hReal : Realized F hp .root P := by
    have h : Realized F hp .root (.root ((2*t)/2) b) :=
      .root (2*t) hv b (fun y=>hθ y.1 y.2)
    rw [hvEq] at h
    exact h
  let Δ := fun y : X×X=>-(∑j,primitiveWeight (s*A) hp (2*t) j •
    F.force (rootRadius (s*A) j) (F.rootSolve y.1 y.2 j))
  have hΔeq : (fun y : X×X=>b y-y.2)=Δ := by
    funext y
    change θ y.1 y.2-y.2=_
    rw [hθ]
    change y.2-_ -y.2= -_
    abel
  let B := rowPrice A K hK
  have hΔ : LipschitzWith B Δ := by
    have hq : 0<Precision.q A K := Precision.q_pos (by omega)
    have hq₁ : Precision.q A K≤1 := (scheduled_row_inputs hA hK hdy hCut).2.2.1.trans (by norm_num)
    have ha : 0<Precision.a A K := Precision.a_pos (by omega)
    have hP := initial_displacement_price hA hK hdy hCut hk hU hSC hLip x₀ hmode (2*t) hv
    apply lipschitzWith_of_nnnorm_fderiv_le ((hP 0).1.differentiable (by norm_num))
    intro y
    apply NNReal.coe_le_coe.mp
    refine (hP y).2.trans ?_
    have hqi : 1≤(Precision.q A K)⁻¹ := (one_le_inv₀ hq).2 hq₁
    have hpw : (Precision.q A K)⁻¹^5≤(Precision.q A K)⁻¹^9 :=
      pow_le_pow_right₀ hqi (by decide)
    change 2*14680064*(Precision.q A K)⁻¹^5*Precision.a A K≤
      3*14680064*(Precision.q A K)⁻¹^9*Precision.a A K
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by norm_num) hpw (by positivity) (by norm_num)) ha.le
  have hB : LipschitzWith B (fun y : X×X=>b y-y.2) := by rw [hΔeq]; exact hΔ
  have hWeight : weightsOk (scaled .root P) := by
    change |t|≤1
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  have hT : Thermal .root P (Real.sqrt (1-t^2)) := .root t ht b
  obtain ⟨e,j,he,heC,heI,hBook,_⟩ := of_fibres ν .root P hT hFib
  refine ⟨b,e,j,hReal,hFib,hθC,hWeight,hB,hB,hBook,heC,heI,he,?_⟩
  intro g₁ g₂ z
  let w : Tape X 0 := (z.1.1,comparisonZ g₁ g₂ z)
  have h := congrArg (fun q : Tape X 0=>q.2) (he w)
  change (e w).2=θ z.1.1 (comparisonZ g₁ g₂ z) at h
  change rootReadout F g₁ g₂ (2*t) z=z.1.1+t • (e w).2
  rw [h,hTrace,hvEq]

end
end ColdStartV13.VisitStackOriginalInitialGeometry
#print axioms ColdStartV13.VisitStackOriginalInitialGeometry.actual
