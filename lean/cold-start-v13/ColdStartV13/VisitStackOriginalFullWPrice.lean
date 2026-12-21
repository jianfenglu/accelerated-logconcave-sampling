import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackHstarPhysical

namespace ColdStartV13.VisitStackOriginalFullWPrice
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitStackFullSourceLaw ColdStartV13.VisitStackOriginalFullW
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.VisitStackAmbientCurvature (Point energy)
open ColdStartV13.VisitStackDiscreteAmbientMatch (Completion complete)
open ColdStartV13.VisitStackHstarActive (Hstar)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped ContDiff
noncomputable section
variable {d m n p : ℕ} {q a L : ℝ}
local notation "X" => Space d
local notation "T" => Tape X n

/-- Lift the tested Hstar price from the chronological active tape to the
actual full fitted observed law. The provided completion is exactly the
one received by the manuscript Hstar; no complement score is charged. -/
theorem actual {ν : Measure X} {R : Radii n} {P : Program X n} {ρ : ℝ}
    {U : X→ℝ} {F : Frame p q L X} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (book : Book ν R P ρ e j)
    (hPrice : VisitStackHstarPhysical.Price (a:=a) U F R P)
    (r : Slots m n) (hr : r.rows.Nodup) (x : X) (a' : ArraySpace m d) :
    ∃ (root : Clock p→Point d) (rows : Fin n→Cube p→Point d),
      ∀ (C : Completion d n), let V := complete C root rows
      (∀ i (w : X), IntervalIntegrable (fun u=>energy U a (V.flow i u) w) volume 0 (V.duration i)) →
      ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) (b : Fin m→ℝ) (z : X),
      let G := fitted r hr e
      let s := assignedRadius r R
      let hs := fun k=>(assignedRadius_pos r R k).ne'
      let v := fromRows (fun i=>b (label r i))
      let W := fun y=>dArray G (G.symm (y,a')) (lift b z)-lift b z
      ‖W x‖^2 ≤ commonPrice q a*‖v‖^2*Hstar U a V z ∧
      hsSq basis (fderiv ℝ (fun y=>scale s hs (W y)) x) ≤ commonPrice q a*‖v‖^2*Hstar U a V z := by
  obtain ⟨c,hc,hcD,hcI,_,hObs,_,hNative⟩ := hPrice
  obtain ⟨root,rows,hRows⟩ := hNative x (selectArray r a')
  refine ⟨root,rows,?_⟩
  intro C V hInt I hI basis b z G s hs v W
  have hTest := fixed_book basis book r hr c hc hObs hcD hcI a' x z b
  have hBounds := (hRows C hInt).2 basis v z
  exact ⟨hTest.1.trans_le hBounds.2.1,hTest.2.trans_le hBounds.2.2.1⟩

end
end ColdStartV13.VisitStackOriginalFullWPrice
#print axioms ColdStartV13.VisitStackOriginalFullWPrice.actual
