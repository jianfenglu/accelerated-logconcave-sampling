import ColdStartV13.VisitStackActualThermalWitness
import ColdStartV13.VisitStackActualRelativeLog

namespace ColdStartV13.VisitStackNativeReferenceWitness
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackThermalProgram ColdStartV13.VisitStackNativeDetBook
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackActualRelativeLog
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackActualThermalWitness
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitAncestralStack ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature
open scoped ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n
local notation "Arr" => Array E n
local notation "S" => E×Arr

/-- The normalized relative likelihood formula for the actual native
fitted chart on one original physical word. The raw positive density
is arbitrary because this identity is about its reference change,
not an assumption that the true input is Gaussian. -/
def Attached (μ : Measure E) (R : Radii n) (P : Program E n) (r : ℝ) : Prop :=
  ∃ (c : T≃T) (j : Fin (n+1)→T→ℝ),
    (∀y,c y=chart P y) ∧ ContDiff ℝ 3 c ∧ ContDiff ℝ 3 c.symm ∧ Book μ R P r c j ∧
    ∀ (f : T→ℝ), (∀y,0<f y) →
      let D := (scalePair R).symm.trans (tapeIso n : S≃L[ℝ]T)
      let e := (D.toEquiv.trans c).trans D.symm.toEquiv
      let raw := relative f (rawRef μ) ∘ D
      let obs := relative (observed c f) (obsRef μ P r) ∘ D
      (fun y=>obs y-raw (e.symm y))=fun y=>∑i,j i (D y)

theorem of_fibres (μ : Measure E) [IsProbabilityMeasure μ]
    (R : Radii n) (P : Program E n) {r : ℝ} (hT : Thermal R P r) (hF : KnownFibres P) :
    Attached μ R P r := by
  obtain ⟨c,J,hc,hC,hCi,hD,_⟩ := VisitStackNativeDetBook.product P hF
  obtain ⟨j,hJ⟩ := VisitStackActualReferenceProduct.of_native (μ:=μ) hT hD
  exact ⟨c,j,hc,hC,hCi,hJ,fun f hf=>VisitStackActualRelativeLog.scaled hJ (VisitStackThermalProgram.positive hT) f hf⟩

/-- The actual *ancestral* comparison trace comes with the precise
reference telescope in its original physical gain/radius coordinates. -/
theorem ancestral {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ (R : Radii l.length) (P : Program E l.length),
      Attached μ R P (radius (Precision.q A K) i l) ∧
      ∀g₁ g₂ (z : Input (s*A) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl := by
  intro F hp
  obtain ⟨R,P,_,hF,_,_,_,_,_,hT,hTrace⟩ :=
    actual_ancestral_fibre hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
  exact ⟨R,P,of_fibres μ R P hT hF,fun _ _ _=>(hTrace _ _ _).1⟩

/-- The same exact native formula on the actual local terminal
observation, with the final physical gain and fitted W/G readout. -/
theorem endpoint {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : E→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) (u : UBox)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    let q := Precision.q A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l hl
    ∃ (R : Radii (l.length+1)) (P : Program E (l.length+1)),
      Attached μ R P (radius q i l*noiseScale (time (s*A) (q^2) u.2.1) (tilt (q^2) (Precision.bits A K s) u.2.2)) ∧
      ∀g₁ g₂ (z : Input (s*A) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z) := by
  intro q F hp w
  obtain ⟨R,P,_,hF,_,_,_,_,_,hT,hTrace⟩ :=
    actual_endpoint_fibre hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl u
  exact ⟨R,P,of_fibres μ R P hT hF,hTrace⟩
end
end ColdStartV13.VisitStackNativeReferenceWitness
#print axioms ColdStartV13.VisitStackNativeReferenceWitness.ancestral
#print axioms ColdStartV13.VisitStackNativeReferenceWitness.endpoint
