import ColdStartV13.V0806NativeStackTransfer
import ColdStartV13.V0806ChronologicalFirst
import ColdStartV13.V0806ChronologicalRegularity
import ColdStartV13.VisitStackWholeTreeTaggedCurvatureBundle
import ColdStartV13.VisitStackOriginalNativeCurvatureBudget
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackActualWholePrices
import ColdStartV13.VisitStackHstarNumerics
import ColdStartV13.VisitStackDiscreteCurvatureUnique

/-! Every signed local endpoint, at every allowed terminal clock triple,
has its *whole* tested W and frozen HS bound on the genuine chronological
raw draw. Only its ancestral rows are changed; the arbitrary complement
does not contribute additional scalar-column mass. -/
namespace ColdStartV13.V0806SignedChronologicalStack
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackActualWholePrices (scheduled_fixed_price)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq fixed restrict_norm_sq)
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead smooth_mono)
open ColdStartV13.VisitPositionFixedStackChart (input input_output)
open ColdStartV13.VisitStackPureGlobalFirst (native_first)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackAmbientCount (comparison_grid_count)
open ColdStartV13.VisitScheduledAccuracy (schedule_depth_le_inverse_q)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Both operator estimates for the same named physical chart and its
assigned radii; the second freezes the tested vector while taking the
spatial derivative at fixed observed array. -/
def Geometry (D : Data d) (height : D.H=h+1) (i k : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h) (R : Radii (l.length+1))
    (C : State d (M D.p h)≃State d (M D.p h)) : Prop :=
    let r := fullSlots i hi (k::l) hl
    V0806ChronologicalFirst.First D r R C ∧
    ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (_g₁ _g₂ : ℝ) (x z : X)
      (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ)
      {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
      let raw := (x,keep (select (p:=D.p) (h:=h)) y')
      let W := fun v : X => dArray C (C.symm (v,(C raw).2)) (lift b z)-lift b z
      let s := assignedRadius r R
      let hs := fun j=>(assignedRadius_pos r R j).ne'
      let S := weighted 0 (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z))
      ENNReal.ofReal (‖dArray C raw (lift b z)-lift b z‖^2+
        hsSq basis (fderiv ℝ (fun v=>scale s hs (W v)) x))≤
        ENNReal.ofReal (2*commonPrice D.q D.a*(∑j,(b j)^2))*(((l.length+1+1:ℕ):ℝ≥0∞)*S)

set_option maxHeartbeats 1300000 in
theorem actual (D : Data d) (height : D.H=h+1) (i k : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h) (u : UBox) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let r := fullSlots i hi (k::l) hl
    let hr := rows_nodup i hi (k::l) hl
    ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1))
      (e : Tape X (l.length+1)≃Tape X (l.length+1)),
      TaggedEndpoint (depth:=h) D.frame i l R P ∧ VisitStackNativeFibreChart.KnownFibres P ∧
      VisitStackScaledPath.weightsOk (VisitStackScaleConjugacy.scaled R P) ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀z,e z=VisitStackScaledPath.chart P z) ∧
      (∀ g₁ g₂ (z : Input D.p (h+1) d),
        e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace D.frame D.p1 g₁ g₂ i z l (Nat.le_of_succ_le hl),actualLocalReadout D.frame g₁ g₂ w u z)) ∧
      V0806ChronologicalRegularity.Regular (fitted r hr e) ∧
      V0806ChronologicalFirst.First D r R (fitted r hr e) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (_g₁ _g₂ : ℝ) (x z : X)
        (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ)
        {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
        let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
        let raw := (x,keep (select (p:=D.p) (h:=h)) y')
        let C := fitted r hr e
        let W := fun v : X => dArray C (C.symm (v,(C raw).2)) (lift b z)-lift b z
        let s := assignedRadius r R
        let hs := fun j=>(assignedRadius_pos r R j).ne'
        let S := weighted 0 (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z))
        ENNReal.ofReal (‖dArray C raw (lift b z)-lift b z‖^2+
          hsSq basis (fderiv ℝ (fun v=>scale s hs (W v)) x))≤
          ENNReal.ofReal (2*commonPrice D.q D.a*(∑j,(b j)^2))*(((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
  intro w r hr
  have hA : 90≤D.A := by have := D.hA; omega
  have hh : D.H≤D.k := Nat.div_le_self _ _
  have hN : l.length+1≤D.k := by omega
  obtain ⟨R,P,hReal,hFib,hP,hR,hW,hSmall,hMix,hTag,hTrace⟩ :=
    VisitStackOriginalTaggedEndpoint.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode h i l
      (Nat.le_of_succ_le hl) u
  obtain ⟨e,he,_,heD,heI⟩ := VisitStackNativeFibreChart.chart_equiv P hFib
  obtain ⟨H,hDisc,htest⟩ := V0806NativeStackTransfer.actual D hN R P hReal hFib hP hR hW hSmall hMix
    r hr e he heD heI
  refine ⟨R,P,e,hTag,hFib,hW,heD,heI,he,fun a b z=>(he _).trans (hTrace a b z),
    V0806ChronologicalRegularity.actual D R P hReal r hr e he,
    V0806ChronologicalFirst.actual D height hN R P hFib hR hW hSmall hMix r hr e he heD heI,?_⟩
  intro t ht choice g₁ g₂ x z y b I iI basis y' raw C W s hs S
  let μ := gibbs (scaledPotential D.U D.a)
  let V := H (nativeRead R P (x,selectArray r raw.2)) z
  let K := commonPrice D.q D.a
  let A := 2*K*(∑j,(b j)^2)
  have hAll : ‖dArray C raw (lift b z)-lift b z‖^2+
      hsSq basis (fderiv ℝ (fun a=>scale s hs (W a)) x)≤A*V :=
    htest x raw.2 z b basis
  have hK : 0≤K := by dsimp [K,commonPrice]; have := D.pars.1; have := D.frame.q_pos; positivity
  have hVA : ENNReal.ofReal V≤(((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
    have hAddress := VisitStackWholeTreeTaggedCurvatureRead.actual i k hi l hl R P hTag hR μ u g₁ g₂ raw z H hDisc
    change V=_ at hAddress
    rw [hAddress]
    exact VisitStackOriginalNativeCurvatureBudget.actual D height i hi ht choice u g₁ g₂ x z y (k::l) hl
  have hAp : 0≤A := by dsimp only [A]; positivity
  exact (ENNReal.ofReal_le_ofReal hAll).trans ((ENNReal.ofReal_mul hAp).trans_le
    (mul_le_mul_of_nonneg_left hVA (by positivity)))

#print axioms actual
end
end ColdStartV13.V0806SignedChronologicalStack

#assert_standard_axioms ColdStartV13.V0806SignedChronologicalStack.actual
