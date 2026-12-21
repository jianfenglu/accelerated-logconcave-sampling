import ColdStartV13.VisitMeanForceAncestralLiteralChronology
import ColdStartV13.VisitStackActualReferenceProduct

namespace ColdStartV13.V0808GainGridBookPrefix
open Set MeasureTheory
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackNativeFibreChart (KnownFibres)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackThermalProgram (Thermal)
open ColdStartV13.VisitStackScheduledReference (local_noise_scale)
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.Quadrature
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.GaussianObservationTwo (noiseScale)
noncomputable section
variable {d p depth : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The tagged chronological ancestor program also carries exactly
its literal thermal radii. This does not choose a second program:
every root time and every output affine coefficient is taken from
the same original literal chronology witness. -/
theorem actual (F : Frame p q L X) (hp : 1≤p) (i : Clock p)
    {l : List (Clock p)} {R : Radii l.length} {P : Program X l.length}
    (H : LiteralChronology (depth:=depth) F i l R P) :
    Thermal R P (radius q i l) := by
  induction H with
  | nil f =>
    let v := node ((2^p)^2) i
    have hv := node_mem_unitInterval ((2^p)^2) i
    have ht : v/2∈Icc (0:ℝ) (1/2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    simpa only [radius,rootRadius,List.length_nil,pow_zero,mul_one,v] using Thermal.root (v/2) ht f
  | @append l R P j hP r hr a b f hr₀ ha hb _hParent hT =>
    subst r
    subst a
    subst b
    let g := tAt p (q^2) (outIndex j)
    let h := θAt p (q^2) L (outIndex j)
    have hg0 : Geometry (q^2) L g h :=
      geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor (outIndex j)
    have hp0 : 0<radial g h := by linarith [hg0.radial_bounds.2.2.1,sq_pos_of_pos F.q_pos]
    have hh : g^2+h^2<1 := by nlinarith [hg0.radial_bounds.1,sq_pos_of_pos hp0]
    have ⟨hg,hh₀⟩ := out_coords hp j (q^2) L
    change g=endpoint (q^2) at hg
    change h=0 at hh₀
    have hs := Thermal.append hT hr g h hh f
    have hx : radius q i l*noiseScale g h=radius q i (j::l) := by
      rw [local_noise_scale]
      exact radius_output F.q_pos F.q_ceil hp i j l
    have hNext := hx ▸ hs
    rw [hg,hh₀,mul_zero] at hNext
    exact hNext

/-- Canonical original determinant/reference Book for this exact
prefix Program and radius. Its chart is the same Program function
on every tape, not merely in distribution. -/
theorem prepared (μ : Measure X) (F : Frame p q L X) (hp : 1≤p) (i : Clock p)
    {l : List (Clock p)} {R : Radii l.length} {P : Program X l.length}
    (H : LiteralChronology (depth:=depth) F i l R P) (hP : KnownFibres P) :
    ∃ (c : (Tape X l.length) ≃ (Tape X l.length))
      (j : Fin (l.length+1)→(Tape X l.length)→ℝ),
      Book μ R P (radius q i l) c j ∧ ContDiff ℝ 3 c ∧ ContDiff ℝ 3 c.symm ∧
        ∀ x, c x=VisitStackScaledPath.chart P x := by
  have hT := actual F hp i H
  obtain ⟨c,J,hc,hF,hI,hDet,_⟩ := VisitStackNativeDetBook.product P hP
  obtain ⟨j,hBook⟩ := VisitStackActualReferenceProduct.of_native (μ:=μ) hT hDet
  exact ⟨c,j,hBook,hF,hI,hc⟩

end
end ColdStartV13.V0808GainGridBookPrefix
#print axioms ColdStartV13.V0808GainGridBookPrefix.actual
#print axioms ColdStartV13.V0808GainGridBookPrefix.prepared
