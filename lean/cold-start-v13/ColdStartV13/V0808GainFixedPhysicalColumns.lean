import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.V0808GainNativeTangents

/-! In the same compact chart, the geometric gain and both kinds of
actual gain tangents have no lower-precision dependence off the spare. -/
namespace ColdStartV13.V0808GainFixedPhysicalColumns
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (tangent)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body select select_cast)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.V0808GainNormalizedAngularMarks (physical)
open ColdStartV13.V0808GainNativeTangents (db)
noncomputable section
variable {grid h : ℕ}
local notation "n" => physicalCount grid h + size grid h
local notation "j" => Fin.last n

theorem compact (ζ : Reduction grid (h+1)) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    physical j (precisionGain p) (column ζ s p)=Fin.snoc (physicalCoeffs ζ s) 0 :=
  VisitGainColumnPhysicalSplit.nonspare_col (physicalCoeffs ζ s) hp

/-- The dependent row index is exactly the selected original row
(not just one with the same numerical tangent). This applies to the
length and uniform auxiliary tangent delivered by NativeTangents. -/
theorem actual (u v : Fin (Total grid (h+1))→ℝ) {p : ℝ} (hp : 10≤p) :
    physical j (precisionGain p) (db p (tangent (precisionGain p) u v))=
      Fin.snoc (fun i : Fin n=>v (body (p:=grid) (h:=h) i)) 0 := by
  have hβ : 0<precisionGain p := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  funext i
  induction i using Fin.lastCases with
  | last => simp [physical]
  | cast i =>
    simp only [physical,ite_eq_right (Fin.castSucc_ne_last i),db,select_cast,tangent,
      Fin.lastCases_castSucc,Fin.snoc_castSucc,mul_div_cancel₀ _ hβ.ne']

end
end ColdStartV13.V0808GainFixedPhysicalColumns

#assert_standard_axioms ColdStartV13.V0808GainFixedPhysicalColumns.compact
#assert_standard_axioms ColdStartV13.V0808GainFixedPhysicalColumns.actual
#print axioms ColdStartV13.V0808GainFixedPhysicalColumns.compact
#print axioms ColdStartV13.V0808GainFixedPhysicalColumns.actual
