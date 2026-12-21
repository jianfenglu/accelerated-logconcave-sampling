import ColdStartV13.VisitStackFullSourceLaw
import ColdStartV13.VisitStackScheduledRawMark
import ColdStartV13.VisitStackNativeReferenceWitness
import ColdStartV13.VisitNativeTraceReinsertion

namespace ColdStartV13.VisitStackOriginalEndpointScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeTraceReinsertion ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledReadRows ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitStackFullLagPrice
open ColdStartV13.VisitStackFullSourceLaw ColdStartV13.VisitStackNativeReferenceWitness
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
local notation "H" => WithLp 2 S

/-- Physical score and true observed density with one original source,
one chronological realization, and unchanged complement. -/
def Paid (ν : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (e : T≃T) (j : Fin (n+1)→T→ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (Γ : Measure S) (f : S→ℝ) : Prop :=
  let c := fitted r hr e
  let G := undo (d:=d) r R
  let γ := (Γ.map c).map G.symm
  Book ν R P ρ e j ∧ Γ=densityLaw (vol d m) f ∧
    Γ.map c=densityLaw (vol d m) (imagePDF c f) ∧
    ContDiff ℝ 2 (imagePDF c f) ∧ (∀y,0 < imagePDF c f y) ∧
    ∃ M : H→ReadIdx n→X, Continuous M ∧
      (∀y : S,Marked ν R P e j (r.pack (c y))
        ((fderiv ℝ (rawLog ν f) y).comp r.fill) (M (G.symm (c y)))) ∧
      (∫⁻w,ENNReal.ofReal (‖scaledScore ν R P ρ r hr e f w‖^2) ∂γ) ≤
        ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
          ∑i,∫⁻w,ENNReal.ofReal (‖M w i‖^2) ∂γ

theorem attach {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n} {P : Program X n}
    {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (hP : weightsOk (scaled R P))
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (r : Slots m n) (hr : r.rows.Nodup) (Γ : Measure S) (f : S→ℝ)
    (hD : Γ=densityLaw (vol d m) f) (hF : ContDiff ℝ 2 f) (hf : ∀y,0 < f y)
    (hR : ContDiff ℝ 2 (rawLog ν f)) : Paid ν R P ρ e j r hr Γ f := by
  obtain ⟨hObs,hC,hPos⟩ := VisitStackFullSourceLaw.density r hr e he hi Γ f hf hF hD
  exact ⟨B,hD,hObs,hC,hPos,VisitStackFullSourceLaw.actual B hρ hP r hr Γ f hf hR⟩

/-- The full source law and its physical radius-paid score bound on
the manuscript's actual local endpoint, with exactly its fitted
readout, ancestors, and original signed thermal gains. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i∈rootIndices (s*A)) (k : Clock (s*A))
    (l : List (Clock (s*A))) (hn : l.length+1≤nw) (hd : l.length+1≤depth) (u : UBox)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep time₀ : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) (depth+1) nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀j,0≤ζ j) (hζ₁ : ∀j,ζ j≤1) {p : ℝ} (hp : 10≤p) :
    let q := Precision.q A K
    let ν := gibbs (scaledPotential U (Precision.a A K))
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hGrid := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let r := slots depth nw i (k::l) hn
    let hr := slots_nodup i hi (k::l) hn hd
    let hM := congrArg (·+1) (paddedRows_length (s*A) (depth+1) nw g₁ g₂)
    let Γ := reindex hM (rawLaw F depth ξ history jstep (depth+1) nw time₀ g₁ g₂ paths ζ p)
    let ρ := radius q i l*noiseScale (time (s*A) (q^2) u.2.1) (tilt (q^2) (Precision.bits A K s) u.2.2)
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1))
      (e : Tape X (l.length+1)≃Tape X (l.length+1)) (j : Fin (l.length+2)→Tape X (l.length+1)→ℝ)
      (f : State d (dim (s*A) depth nw)→ℝ),
      Paid ν R P ρ e j r hr Γ f ∧
      ∀ a b (z : Input (s*A) (depth+1) d) y,
        fitted r hr e (write r y (rawTrace a b i z l,actualW w z,actualG a b w z)) =
          write r y (obsTrace F hGrid a b i z l (Nat.le_of_succ_le hd),actualLocalReadout F a b w u z) := by
  intro q ν F hGrid w r hr hM Γ ρ
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable (Precision.a_pos (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨R,P,_,hF,_,_,hWeight,_,_,hT,hTrace⟩ :=
    actual_endpoint_fibre hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l (Nat.le_of_succ_le hd) u
  obtain ⟨e,j,hEq,he,hei,hBook,_⟩ := of_fibres ν R P hT hF
  obtain ⟨g,_,_,hLaw,hSmooth,hPos,hRaw,_⟩ := VisitStackScheduledRawMark.actual
    F depth hξ history jstep ν nw time₀ hGrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  refine ⟨R,P,e,j,_,attach hBook (VisitStackThermalProgram.positive hT) hWeight he hei
    r hr Γ _ hLaw hSmooth hPos hRaw,?_⟩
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
end ColdStartV13.VisitStackOriginalEndpointScore
#print axioms ColdStartV13.VisitStackOriginalEndpointScore.attach
#print axioms ColdStartV13.VisitStackOriginalEndpointScore.actual
