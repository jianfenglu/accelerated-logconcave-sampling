import ColdStartV13.VisitGaussianV0704Step31HistoryProduct
import ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice
import ColdStartV13.VisitGaussianNativeComparisonStep

namespace ColdStartV13.VisitGaussianV0704NativeCursorPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitGaussianOffTreeEndG ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests ColdStartV13.VisitGaussianV0704Step31HistoryProduct
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- Original δ⁻¹-weighted local end-clock mismatch at a randomly
entered saved state, on the one actual native physical tape. The
entering state is a measured function of the literal exposed addresses;
no Gaussian independence or fitted-error assumption is added. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (p : ℕ) (cost : Priced.{0} C B p)
    {b k : ℕ} {cfg : Config C.p d} {past : List (Slot C.p)}
    (s : A C×(Fin past.length→E)→State C.p d)
    (F : Family C b (k+1) cfg s) (hQ : ∀h,Consistent C (s h))
    (owned : Ownership C (k+1) cfg past) (aux : cfg.task=.auxiliary)
    (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let hv := valid C F.ready
    let δ := cfg.row.speed
    let r := cfg.row.radius
    let R := VisitScales.R C.q (r*δ)
    let f := fun w : Realization d=>
      let x := s (entry C P t g₁ g₂ past w)
      let v := step C B (CNoise C P t g₁ g₂ w) k x
      δ⁻¹ • ((B r R δ (center x) 1 (v.W,v.G)).2-fitG C hv (center x) (v.W,v.G))
    MemLp f 2 (baseMeasure d) ∧ rms (baseMeasure d) f≤((base C)⁻¹)^p := by
  intro hv δ r R f
  let μ := historyLaw C P g₁ g₂ past
  have hm : Measurable (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P) := by
    unfold replaceProjection
    fun_prop
  let : IsProbabilityMeasure ((stdGaussian (A C)).map
      (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μ := by unfold μ historyLaw;infer_instance
  have h := VisitGaussianV0704Step28AuxiliaryPrice.price (baseMeasure d) μ C B bank p cost
    s F hQ aux (entry C P t g₁ g₂ past) (CNoise C P t g₁ g₂)
    (VisitGaussianV0704Step31HistoryProduct.actual C P t g₁ g₂ F.ready past owned)
  exact ⟨h.1,h.2⟩

end
end ColdStartV13.VisitGaussianV0704NativeCursorPrice
#print axioms ColdStartV13.VisitGaussianV0704NativeCursorPrice.actual
