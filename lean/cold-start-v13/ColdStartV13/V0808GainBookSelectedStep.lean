import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRayRowBookWitness
import ColdStartV13.V0808GainBookTrueWord

/-! Reconstruct the exact last-append form of the Book on the
already selected chart. The prefix determinant witness is that of the
very same prefix Program. The whole chart is never selected again. -/
namespace ColdStartV13.V0808GainBookSelectedStep
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTriangularTrace (Tape extend)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitStackNativeFibreChart (KnownFibres chart_equiv)
open ColdStartV13.VisitStackRawRefRegularity (inverse_regular)
open ColdStartV13.V0808GainBookTrueWord (Word)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackLocalReferenceFactor (pairDefect)
open ColdStartV13.VisitGrid (Clock time tilt time_bounds tilt_abs)
open ColdStartV13.VisitAncestralStack (rawTrace rawCenter)
open ColdStartV13.ComparisonPhysicalDraws (Input)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitShift (Geometry radial)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.V0808GainNativeAncestorRows (NativeRows)
open ColdStartV13.V0808GainRayRowBookWitness (LocalTape)
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "T" => Tape X

/-- The exact selected array chart and its original complete Book,
displayed as the last append with its actual physical time, gains,
radius, earlier prefix and correction. No fresh sampled law. -/
theorem actual (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) (u : UBox)
    (E : T (l.length+1)≃T (l.length+1)) (hE : LocalTape (h:=h) C i l u E)
    (μ : Measure X) :
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let g := time C.p (C.q^2) u.2.1
    let a := tilt (C.q^2) C.L u.2.2
    ∃ (R : Radii l.length) (P : Program X l.length) (c : T l.length≃T l.length)
      (j : Fin (l.length+1)→T l.length→ℝ) (θ : X→B≃ᵐB),
    let f := fun y : X×B=>θ y.1 y.2
    let J := Fin.snoc (fun k (y : T (l.length+1))=>j k y.1)
      (fun y=>pairDefect μ r g a (θ (center P y.1)) (center P y.1) y.2)
    E=extend c (center P) (fun x=>(θ x).toEquiv) ∧
    NativeRows C.frame C.p1 i h l R P ∧ Word C i μ h l R P c j ∧
    LiteralChronology (depth:=h) C.frame i l R P ∧
    (∀ x, c x=VisitStackScaledPath.chart P x) ∧
    (∀ (g₁ g₂ : ℝ) (z : Input C.p (h+1) d),
      center P (c (rawTrace g₁ g₂ i z l))=rawCenter C.frame g₁ g₂ i l z) ∧
    (∀ x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) ∧
    ContDiff ℝ 3 f ∧ ContDiff ℝ 3 (fun y : X×B=>(θ y.1).symm y.2) ∧
    ContDiff ℝ 3 c ∧ ContDiff ℝ 3 c.symm ∧
    Book μ R P r c j ∧
    weightsOk (scaled (R.append r hr.1) (Program.block P (r*g) (r*a) f)) ∧
    Book μ (R.append r hr.1) (Program.block P (r*g) (r*a) f)
      (r*noiseScale g a) E J := by
  intro r hr g a
  obtain ⟨_,R',P',hWeight,_hTag,hLast,hWhole,_⟩ := hE
  obtain ⟨R,P,e,hL,hNative,hFib,hParent,hR',hP',hExact,hF,hI⟩ := hLast
  have hR : R'=R.append r hr.1 := hR'
  have hP : P'=Program.block P (r*g) (r*a) (fun y=>e y.1 y.2) := hP'
  obtain ⟨c,j,hWord⟩ := V0808GainBookTrueWord.actual C i μ hNative
  have hBook := V0808GainBookTrueWord.as_book C i μ hWord
  have hChart := V0808GainBookTrueWord.chart_eq C i μ hWord
  have hci := inverse_regular hBook
  obtain ⟨c₀,hC₀,_,hc₀,_⟩ := chart_equiv P hFib
  have hc : ContDiff ℝ 3 c := by
    have hc' : c=c₀ := Equiv.ext (fun y=>(hChart y).trans (hC₀ y).symm)
    rw [hc']
    exact hc₀
  let θ : X→B≃ᵐB := fun x=>⟨e x,
    ((hF.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable,
    ((hI.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable⟩
  have hEq : E=extend c (center P) (fun x=>(θ x).toEquiv) := by
    apply Equiv.ext
    intro y
    rw [hWhole y,hP]
    change (VisitStackScaledPath.chart P y.1,e (center P (VisitStackScaledPath.chart P y.1)) y.2)=
      (c y.1,e (center P (c y.1)) y.2)
    rw [hChart]
  have hg := time_bounds C.p (C.q^2) u.2.1.2.1 u.2.1.2.2
  have ha := tilt_abs (R₀:=C.q^2) (L:=(C.L:ℝ))
    (by linarith [C.frame.L_floor]) u.2.2.2.1 u.2.2.2.2
  have hGeom : Geometry (C.q^2) C.L g a :=
    ⟨sq_pos_of_pos C.frame.q_pos,C.frame.q_ceil,C.frame.L_floor,hg.1,hg.2,ha⟩
  have hpos : 0<radial g a := by
    linarith only [hGeom.radial_bounds.2.2.1,sq_pos_of_pos C.frame.q_pos]
  have hDisk : g^2+a^2<1 := by
    nlinarith [hGeom.radial_bounds.1,sq_pos_of_pos hpos]
  refine ⟨R,P,c,j,θ,hEq,hNative,hWord,hL,hChart,?_,hExact,hF,hI,hc,hci,hBook,?_,?_⟩
  · intro g₁ g₂ z
    rw [hChart]
    exact hParent g₁ g₂ z
  · rw [hR,hP] at hWeight
    exact hWeight
  · rw [hEq]
    exact Book.append hBook hci hr.1 g a hDisk (fun y=>θ y.1 y.2) θ (fun _=>rfl) hF hI

#assert_standard_axioms ColdStartV13.V0808GainBookSelectedStep.actual
end
end ColdStartV13.V0808GainBookSelectedStep
