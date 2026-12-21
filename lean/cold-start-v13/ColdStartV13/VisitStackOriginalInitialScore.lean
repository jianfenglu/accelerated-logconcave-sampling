import ColdStartV13.VisitStackOriginalEndpointScore
import ColdStartV13.VisitStackActualRootPrice

namespace ColdStartV13.VisitStackOriginalInitialScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackFullSourceLaw
open ColdStartV13.VisitStackNativeReferenceWitness ColdStartV13.VisitStackThermalProgram
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitStackScheduledRawMark ColdStartV13.VisitStackOriginalEndpointScore
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.VisitContinuousReadoutGrowth
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The same physical score/tape price for every original continuous
initial time, including both endpoints. The saved initial coordinate
is the actual fitted B_t on the same physical zero-th tagged slot. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth nw : ℕ)
    (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2))
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep time₀ : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) (depth+1) nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀j,0≤ζ j) (hζ₁ : ∀j,ζ j≤1) {p : ℝ} (hp : 10≤p) :
    let ν := gibbs (scaledPotential U (Precision.a A K))
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let r : Slots (dim (s*A) depth nw) 0 := .root 0
    let hr : r.rows.Nodup := List.nodup_singleton _
    let hM := congrArg (·+1) (paddedRows_length (s*A) (depth+1) nw g₁ g₂)
    let Γ := reindex hM (rawLaw F depth ξ history jstep (depth+1) nw time₀ g₁ g₂ paths ζ p)
    ∃ (b : X×X→X) (e : Tape X 0≃Tape X 0)
      (j : Fin 1→Tape X 0→ℝ) (f : State d (dim (s*A) depth nw)→ℝ),
      Paid ν .root (.root t b) (Real.sqrt (1-t^2)) e j r hr Γ f ∧
      ∀ a a' (z : Input (s*A) (depth+1) d),
        rootReadout F a a' (2*t) z =
          z.1.1+t • (e (z.1.1,comparisonZ a a' z)).2 := by
  intro ν F r hr hM Γ
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable (Precision.a_pos (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨θ,_,hTrace,hθ,hθi,_,_⟩ := actual_initial_momentum_diffeomorphism_three_price (depth:=depth)
    hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t) hv
  let b := fun w : X×X=>θ w.1 w.2
  let P : Program X 0 := .root t b
  have hFib : KnownFibres P := .root t b θ (fun _=>rfl) hθ hθi
  have hT : Thermal .root P (Real.sqrt (1-t^2)) := .root t ht b
  have hWeight : weightsOk (scaled .root P) := by
    change |t|≤1
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  obtain ⟨e,j,hEq,he,hei,hBook,_⟩ := of_fibres ν .root P hT hFib
  obtain ⟨g,_,_,hLaw,hSmooth,hPos,hRaw,_⟩ := VisitStackScheduledRawMark.actual
    F depth hξ history jstep ν nw time₀ (scheduled_row_inputs hA hK hdy hCut).1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨b,e,j,_,attach hBook (VisitStackThermalProgram.positive hT) hWeight he hei
    r hr Γ _ hLaw hSmooth hPos hRaw,?_⟩
  intro a a' z
  let w : Tape X 0 := (z.1.1,comparisonZ a a' z)
  have heW : (e w).2=θ z.1.1 (comparisonZ a a' z) :=
    congrArg (fun v : Tape X 0=>v.2) (hEq w)
  change rootReadout F a a' (2*t) z=z.1.1+t • (e w).2
  rw [heW,hTrace,show (2*t)/2=t by ring]
end
end ColdStartV13.VisitStackOriginalInitialScore
#print axioms ColdStartV13.VisitStackOriginalInitialScore.actual
