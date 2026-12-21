import ColdStartV13.V0808GainTaggedEndpointBook
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalTrace
import ColdStartV13.V0808GainPhysicalTaggedRead
import ColdStartV13.V0808GainFullRowPay
import ColdStartV13.VisitStackWholeNativeW
import ColdStartV13.VisitStackDiscreteCurvatureUnique
import ColdStartV13.VisitStackOriginalNativeCurvatureBudget
import ColdStartV13.VisitStackScheduledRoutedBudget
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical

/-! Direct simultaneous paid W witness for the manuscript's one actual
selected local grid or sampled-output path. All raw points and old marks
are free. The construction does not ask a second chart to pay W, and
the chosen map is independent of the loss, direction, old law, or mark. -/
namespace ColdStartV13.V0808GainRayRowBookWitness
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.GibbsCurvature
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitStackNativeFibreChart (chart_equiv)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackScaledPath (Program weightsOk)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitShift (radial)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.V0808GainTaggedEndpointBook (Last)
open ColdStartV13.VisitStackWholeNativeW (all_rows)
open ColdStartV13.VisitStackPureGlobalFirst (native_first)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead liftField)
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitNativeChronologicalBridge (selectArray label)
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open scoped NNReal ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The original selected local chart, evaluated on precisely the
physical trace used for its W, lag and fixed-length fourth tests. -/
def Trace (D : Data d) (i : Clock D.p) (l : List (Clock D.p)) (u : UBox)
    (e : Tape X (l.length+1) ≃ Tape X (l.length+1)) : Prop :=
  ∃ hl : l.length<h, ∀ (g₁ g₂ : ℝ) (z : Input D.p (h+1) d),
    let w := rayAt i l hl.le
    e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
      (obsTrace D.frame D.p1 g₁ g₂ i z l hl.le,
        actualLocalReadout D.frame g₁ g₂ w u z)

/-- Actual chronological Book retained with the native tape e selected
by the original W price, for every prescribed positive thermal prior. -/
def LocalTape (D : Data d) (i : Clock D.p) (l : List (Clock D.p)) (u : UBox)
    (e : Tape X (l.length+1) ≃ Tape X (l.length+1)) : Prop :=
  let r := radius D.q i l
  let g := time D.p (D.q^2) u.2.1
  let a := tilt (D.q^2) D.L u.2.2
  Trace (h:=h) D i l u e ∧
  ∃ (R : Radii (l.length+1)) (P : Program X (l.length+1)),
    weightsOk (scaled R P) ∧
    ColdStartV13.VisitStackOriginalTaggedEndpoint.TaggedEndpoint (depth:=h) D.frame i l R P ∧
    Last (depth:=h) D.frame D.p1 i l u R P ∧
    (∀ y,e y=VisitStackScaledPath.chart P y) ∧
    ∀ μ : Measure X, ∃ j,Book μ R P (r*noiseScale g a) e j

theorem actual (D : Data d) (height : D.H=h+1) (i k : Clock D.p)
    (hi : i∈rootIndices D.p) (l : List (Clock D.p)) (hl : l.length+1≤h)
    (u : UBox) :
    let s := fullSlots i hi (k::l) hl
    let hs := rows_nodup i hi (k::l) hl
    let w := rayAt i l (Nat.le_of_succ_le hl)
    ∃ e : Tape X (l.length+1) ≃ Tape X (l.length+1),
      let E := VisitNativeTraceReinsertion.chart s hs e
      LocalTape (h:=h) D i l u e ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      (∀ a,(VisitStackTapeIso.splitCLM (l.length+1) (e a)).1=(VisitStackTapeIso.splitCLM (l.length+1) a).1) ∧
      (∀ (g₁ g₂ : ℝ) (z : Input D.p (h+1) d),
        e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace D.frame D.p1 g₁ g₂ i z l (Nat.le_of_succ_le hl),
            actualLocalReadout D.frame g₁ g₂ w u z)) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (x z : X)
        (y : ArraySpace (Total D.p D.H+1) d) (b : Fin (M D.p h)→ℝ), (∑a,(b a)^2≤4) →
        ENNReal.ofReal (‖displacement E b (take height (x,y)) z‖^2)≤
          ENNReal.ofReal (4*V0808GainPhysicalWCoeff.firstC D.q D.a (l.length+1)*((l.length+1:ℕ)+1:ℝ))*
            weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z)) := by
  intro s hs w
  have hA : 90≤D.A := by have := D.hA;omega
  have hN : l.length+1≤D.k := hl.trans (by
    have hH : D.H≤D.k := Nat.div_le_self _ _
    omega)
  obtain ⟨R,P,hReal,hFib,hSmooth,hUnit,hWeight,_,hMix,hTag,hLast,hBook,hTape⟩ :=
    V0808GainTaggedEndpointBook.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode
      h i l (Nat.le_of_succ_le hl) u
  obtain ⟨e,he,hPos,hD,hI⟩ := chart_equiv P hFib
  have hTrace (g₁ g₂ : ℝ) (z : Input D.p (h+1) d) :
      e (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
        (obsTrace D.frame D.p1 g₁ g₂ i z l (Nat.le_of_succ_le hl),
          actualLocalReadout D.frame g₁ g₂ w u z) :=
    (he (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)).trans (hTape g₁ g₂ z)
  refine ⟨e,⟨⟨Nat.lt_of_succ_le hl,hTrace⟩,R,P,hWeight,hTag,hLast,he,fun μ=>hBook μ e he⟩,
      hD,hI,hPos,hTrace,?_⟩
  · intro t ht choice x z y b hb
    let raw := take height (x,y)
    let v := fromRows (fun a=>b (label s a))
    let E := VisitNativeTraceReinsertion.chart s hs e
    let μ := gibbs (scaledPotential D.U D.a)
    let S := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
    have hSmooth₁ : VisitStackProgramRegularity.smooth 1 P := smooth_mono (by norm_num) P hSmooth
    obtain ⟨Q,hQ,hBill⟩ := all_rows hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode
      R P hSmooth₁ hReal hUnit hWeight hMix (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut hN).1
    obtain ⟨T,hT,hPos,_⟩ := native_first hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip D.x₀ D.hmode
      R P hSmooth₁ hReal
    have heq := discreteH_unique D.frame μ hT hQ
    subst T
    let W := Q (nativeRead R P (raw.1,selectArray s raw.2)) z
    have hN0 : 0≤W := hPos _ _
    have hF : 0≤V0808GainPhysicalWCoeff.firstC D.q D.a (l.length+1) := by
      unfold V0808GainPhysicalWCoeff.firstC
      have := D.pars.1
      positivity
    have hTst := hBill raw.1 (selectArray s raw.2) z v
    change ‖flatten (d:=d) (liftField P (colArray v z) (raw.1,selectArray s raw.2))‖^2≤
      V0808GainPhysicalWCoeff.firstC D.q D.a (l.length+1)*‖v‖^2*W at hTst
    have hPriced : ‖displacement E b raw z‖^2≤
        V0808GainPhysicalWCoeff.firstC D.q D.a (l.length+1)*(∑j,(b j)^2)*W := by
      rw [show ‖displacement E b raw z‖^2=
        ‖flatten (d:=d) (liftField P (colArray v z) (raw.1,selectArray s raw.2))‖^2 from
          V0808GainPhysicalTrace.norm_eq s hs P e he hD hI raw b z]
      exact hTst.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (V0808GainPhysicalTrace.restrict_sq s b) hF) hN0)
    have hRaw := V0808GainPhysicalTaggedRead.Curvature.actual i k hi l hl R P hTag hUnit
      μ u 0 0 raw z Q hQ
    have hBound := VisitStackOriginalNativeCurvatureBudget.actual D height i hi ht choice u 0 0 x z y
      (k::l) hl
    let V := fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z)
    have h0 : weighted 0 V≤S := by
      change weighted 0 V≤weighted t V
      unfold weighted
      simp only [zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,zero_mul,add_zero]
      exact self_le_add_right _ _
    refine V0808GainFullRowPay.pre D.pars.1.le (Finset.sum_nonneg (fun j _=>sq_nonneg (b j))) hb S hPriced ?_
    let zRaw := VisitTerminalRealizeInput.draw 0 0
      (VisitTerminalFullArrayPack.pack D.p h d raw)
    let B := VisitStackNativeCurvatureAddress.rawEnergy D.frame μ i u 0 0 zRaw z (k::l)
    have hRaw' : W = B := hRaw
    have hBound' : ENNReal.ofReal B≤(((l.length+1+1:ℕ)):ℝ≥0∞)*weighted 0 V := hBound
    exact (ENNReal.ofReal_le_ofReal hRaw'.le).trans
      (hBound'.trans (mul_le_mul_of_nonneg_left h0 (by positivity)))

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainRayRowBookWitness.actual
end
end ColdStartV13.V0808GainRayRowBookWitness
