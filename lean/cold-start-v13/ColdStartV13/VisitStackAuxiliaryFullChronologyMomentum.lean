import ColdStartV13.VisitStackOriginalEndpointScore
import ColdStartV13.VisitStackHstarPhysical
import ColdStartV13.VisitStackAuxiliarySamePaidMomentum
import ColdStartV13.VisitStackAuxiliaryFullChronology

namespace ColdStartV13.VisitStackAuxiliaryFullChronologyMomentum
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledReadRows ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitStackFullLagPrice
open ColdStartV13.VisitStackFullSourceLaw ColdStartV13.VisitStackNativeReferenceWitness
open ColdStartV13.VisitStackOriginalEndpointScore
open ColdStartV13.VisitStackRetainedArrayScore ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitStackAuxiliaryFullLabels
open scoped RealInnerProductSpace
open ColdStartV13.VisitStackThermalProgram ColdStartV13.VisitStackActualThermalWitness
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitStackRetainedArrayScore ColdStartV13.VisitStackScheduledRawMark
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitController ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitAncestralStack ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianObservationTwo ColdStartV13.RelativeDeBruijn
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "T" => Tape X n
local notation "S" => State d m

/-- Original full compact tagged law, with a chronological physical
word selected by its complete-tree labels, not by assuming that
the enumeration index of each W equals its depth. Its genuine
signed Book, retained momentum, and Hstar use this same selection. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (hi : i∈rootIndices (s*A)) (k : Clock (s*A))
    (l : List (Clock (s*A))) (hd : l.length+1≤depth)
    (hLen : l.length+1≤K) (u : UBox)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep time₀ : ℕ) (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows (s*A) (depth+1) (VisitStackAuxiliaryFullLabels.size (s*A) depth) g₁ g₂).length→ℝ)
    (hζ₀ : ∀j,0≤ζ j) (hζ₁ : ∀j,ζ j≤1) {p : ℝ} (hp : 10≤p) :
    let q := Precision.q A K
    let ν := gibbs (scaledPotential U (Precision.a A K))
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hGrid := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let nw := VisitStackAuxiliaryFullLabels.size (s*A) depth
    let r := VisitStackAuxiliaryFullChronology.fullSlots i hi (k::l) hd
    let hr := VisitStackAuxiliaryFullChronology.rows_nodup i hi (k::l) hd
    let n := (paddedRows (s*A) (depth+1) nw g₁ g₂).length
    let m := dim (s*A) depth nw
    let hM : n+1=m := congrArg (·+1) (paddedRows_length (s*A) (depth+1) nw g₁ g₂)
    let Γ := reindex hM (rawLaw F depth ξ history jstep (depth+1) nw time₀ g₁ g₂ (paths (s*A) depth) ζ p)
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let β := precisionGain p
    let b := observedColumn (spareCompletion (reduced (paddedCoeff (s*A) (depth+1) nw g₁ g₂) ζ))
      (Fin.last n) β
    let B : Fin m→ℝ := hM ▸ b
    let e₀ := fun i=>β*B i
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    let Z := fun y : State d m =>
      lift e₀ (VisitCoefficientReadJets.z (Λ.condKernel y.1) β (normalizedRead β e₀ y.2))
    let ρ := radius q i l*noiseScale (time (s*A) (q^2) u.2.1) (tilt (q^2) (Precision.bits A K s) u.2.2)
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1))
      (e : Tape X (l.length+1)≃Tape X (l.length+1)) (j : Fin (l.length+2)→Tape X (l.length+1)→ℝ)
      (f : State d (dim (s*A) depth nw)→ℝ),
      Paid ν R P ρ e j r hr Γ f ∧
      VisitStackAuxiliarySamePaidMomentum.Witness ν R P ρ e j r hr Γ f Z ∧
      VisitStackHstarPhysical.Price (a:=Precision.a A K) U F R P ∧
      ∀ a b (z : Input (s*A) (depth+1) d) y,
        fitted r hr e (write r y (rawTrace a b i z l,actualW w z,actualG a b w z)) =
          write r y (obsTrace F hGrid a b i z l (Nat.le_of_succ_le hd),actualLocalReadout F a b w u z) := by
  intro q ν F hGrid w nw r hr n m hM Γ Λ β b B e₀ Z ρ
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable (Precision.a_pos (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨R,P,hReal,hF,hSmoothProgram,hUnit,hWeight,hSmall,hMixed,hT,hTrace⟩ :=
    VisitStackActualThermalWitness.actual_endpoint_fibre hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l (Nat.le_of_succ_le hd) u
  obtain ⟨e,j,hEq,he,hei,hBook,_⟩ := of_fibres ν R P hT hF
  obtain ⟨g,_,_,hLaw,hSmooth,hPos,hRaw,hVect⟩ := VisitStackScheduledRawMark.actual
    F depth hξ history jstep ν nw time₀ hGrid g₁ g₂ (paths (s*A) depth) (paths_inj (s*A) depth) ζ hζ₀ hζ₁ hp
  have hHstar : VisitStackHstarPhysical.Price (a:=Precision.a A K) U F R P :=
    VisitStackHstarNative.actual_tested hA hK hdy hCut hLen hk hU hSC hLip x₀ hmode
      R P hSmoothProgram hReal hF hUnit hWeight hSmall hMixed
  let f := physicalRaw (lift (d:=d) B) g
  have hPaid : Paid ν R P ρ e j r hr Γ f :=
    attach hBook (VisitStackThermalProgram.positive hT) hWeight he hei
      r hr Γ f hLaw hSmooth hPos hRaw
  refine ⟨R,P,e,j,f,hPaid,VisitStackAuxiliarySamePaidMomentum.of_paid ν R P ρ e j r hr Γ f Z he hei hPaid hVect,hHstar,?_⟩
  intro a b z y
  let r' : Slots (dim (s*A) depth nw) (l.length+1) := r
  have hr' : r'.rows.Nodup := hr
  let a₀ : Tape X (l.length+1) := (rawTrace a b i z l,actualW w z,actualG a b w z)
  let a₁ : Tape X (l.length+1) :=
    (obsTrace F hGrid a b i z l (Nat.le_of_succ_le hd),actualLocalReadout F a b w u z)
  have hRow : e a₀=a₁ := (hEq a₀).trans (hTrace a b z)
  change VisitNativeTraceReinsertion.chart r' hr' e (write r' y a₀)=write r' y a₁
  exact (chart_write r' hr' e y a₀).trans (congrArg (write r' y) hRow)
end
end ColdStartV13.VisitStackAuxiliaryFullChronologyMomentum
#print axioms ColdStartV13.VisitStackAuxiliaryFullChronologyMomentum.actual
