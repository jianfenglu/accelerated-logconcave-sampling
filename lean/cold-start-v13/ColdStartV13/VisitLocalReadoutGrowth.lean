import ColdStartV13.VisitContinuousReadoutGrowth

/-! Exact local observation-coordinate readouts at continuous clock, gain,
and angle, uniformly bounded by the checked tensor row coefficients. -/
namespace ColdStartV13.VisitLocalReadoutGrowth
open MeasureTheory Set
open ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableBounds
open scoped NNReal BigOperators

open private thetaW_bound thetaG_bound from ColdStartV13.VisitCoefficients

set_option maxHeartbeats 1500000

noncomputable section

variable {D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

abbrev UBox := (Set.Icc (0:ℝ) 1) × (Set.Icc (0:ℝ) 1) × (Set.Icc (0:ℝ) 1)

def localReadout (p : ℕ) (r δ R L : ℝ)
    (W G : D → E) (F : Cube p → D → E) (ξ : UBox) (x : D) : E × E :=
  (W x + ∑ j, thetaW p r δ R L ξ.1 ξ.2.1 ξ.2.2 j • F j x,
   G x + ∑ j, thetaG p r δ R L ξ.1 ξ.2.2 j • F j x)

theorem localReadout_uniform (p : ℕ) {r δ R L : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hR : 0 < R) (hL : 0 < L)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p R ≤ L)
    (W G : D → E) (F : Cube p → D → E) {kW kG kF : NNReal}
    (hW : LipschitzWith kW W) (hG : LipschitzWith kG G)
    (hF : ∀ j, LipschitzWith kF (F j)) {B : ℝ} (hB : 0 ≤ B)
    (hF0 : ∀ j, ‖F j 0‖ ≤ B) :
    ∃ K : NNReal, ∃ M ≥ (0:ℝ),
      (∀ ξ, LipschitzWith K (localReadout p r δ R L W G F ξ)) ∧
      (∀ ξ, ‖localReadout p r δ R L W G F ξ 0‖ ≤ M) := by
  let wW : UBox → Cube p → ℝ := fun u => thetaW p r δ R L u.1 u.2.1 u.2.2
  let wG : UBox → Cube p → ℝ := fun u => thetaG p r δ R L u.1 u.2.2
  let CW : NNReal := ⟨r*(24*L/√(↑(2^p:ℕ):ℝ)) + δ/(R^2/L)*(16*L/√(↑(2^p:ℕ):ℝ)),
    by positivity⟩
  let CG : NNReal := ⟨δ*(16/(↑(2^p:ℕ):ℝ)) + r*(R^2/L)*(16/√(↑(2^p:ℕ):ℝ)),
    by positivity⟩
  have hCW (u : UBox) (j : Cube p) : |wW u j| ≤ CW :=
    (abs_coordinate_le_row _ _).trans
      (thetaW_bound hr hδ hR hL hα u.1.2 u.2.1.2 u.2.2.2)
  have hCG (u : UBox) (j : Cube p) : |wG u j| ≤ CG :=
    (abs_coordinate_le_row _ _).trans (thetaG_bound hr hδ hL u.1.2 u.2.2.2)
  let MW := ‖W 0‖ + (Fintype.card (Cube p):ℝ)*CW*B
  let MG := ‖G 0‖ + (Fintype.card (Cube p):ℝ)*CG*B
  refine ⟨max (kW+(Fintype.card (Cube p):NNReal)*CW*kF)
    (kG+(Fintype.card (Cube p):NNReal)*CG*kF), max MW MG, ?_,?_,?_⟩
  · exact (show 0 ≤ MW by dsimp [MW]; positivity).trans (le_max_left _ _)
  · intro ξ
    exact (hW.add (weighted_chart_lipschitz F wW hF hCW ξ)).prodMk
      (hG.add (weighted_chart_lipschitz F wG hF hCG ξ))
  · intro ξ
    change max ‖W 0 + ∑ j, wW ξ j • F j 0‖ ‖G 0 + ∑ j, wG ξ j • F j 0‖ ≤ _
    refine max_le_max ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
    · exact add_le_add_right (weighted_chart_origin F wW hB CW.coe_nonneg hF0 hCW ξ) _
    · exact add_le_add_right (weighted_chart_origin F wG hB CG.coe_nonneg hF0 hCG ξ) _

end
end ColdStartV13.VisitLocalReadoutGrowth
#print axioms ColdStartV13.VisitLocalReadoutGrowth.localReadout_uniform
