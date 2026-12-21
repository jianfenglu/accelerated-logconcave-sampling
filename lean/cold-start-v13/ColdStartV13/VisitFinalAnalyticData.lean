import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.V13OriginalNormalization

/-! The literal inputs to the actual analytic comparison and native
implementation from the existing original-coordinate assumptions.
C¹ regularity and ordinary derivative norm control are consequences
of the given differentiability and Lipschitz gradient, not added assumptions. -/
namespace ColdStartV13.VisitFinalAnalyticData
open Set InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V13OriginalNormalization ColdStartV13.Precision
open scoped NNReal
noncomputable section
variable {d : ℕ} [Nontrivial (Space d)]
local notation "X" => Space d

def actual {U : X→ℝ} (hD : Differentiable ℝ U) (xstar : X)
    {m : ℝ} (hm : 0<m) {L : ℝ≥0}
    (hSC : StrongConvexOn univ m U) (hLip : LipschitzWith L (gradient U))
    (hMode : ∀ x,U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hA : 16*(cut+10)≤A)
    (hBranch : (L:ℝ)/m≤size d ε^cut) : Data d := by
  have hLower : m≤(L:ℝ) := original_condition_ge_one hSC hD hLip
  have hL : 0<(L:ℝ) := hm.trans_le hLower
  let V := normalized U xstar L
  have hVD : Differentiable ℝ V := normalized_diff hD xstar L
  have hVG : LipschitzWith 1 (gradient V) :=
    normalized_gradient_lip hD (by exact_mod_cast hL) hLip xstar
  have hVF (x y : X) : ‖fderiv ℝ V x-fderiv ℝ V y‖≤‖x-y‖ := by
    rw [←toDual_gradient,←toDual_gradient,←map_sub,LinearIsometryEquiv.norm_map]
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hVG.dist_le_mul x y
  have hDF : LipschitzWith 1 (fderiv ℝ V) :=
    LipschitzWith.of_dist_le_mul fun x y=>by simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hVF x y
  have hCV : ContDiff ℝ 1 V := contDiff_one_iff_fderiv.mpr ⟨hVD,hDF.continuous⟩
  have hκ : 1≤(L:ℝ)/m := (le_div_iff₀ hm).2 (by simpa only [one_mul] using hLower)
  have hVSC : StrongConvexOn univ ((L:ℝ)/m)⁻¹ V := by
    rw [inv_div]
    exact normalized_strong hSC hL xstar
  have hVM : ∀x,V 0≤V x := by
    intro x
    change normalized U xstar L 0≤_
    rw [normalized_zero]
    exact normalized_nonneg hMode L x
  exact {
    A := A
    cutoff := cut
    eps := ε
    κ := (L:ℝ)/m
    hA := hA
    hk := hκ
    hku := hBranch
    U := V
    hU := hCV
    hsc := hVSC
    hlip := hVF
    x₀ := 0
    hmode := hVM
  }

/-- The analytical data is literally the executed normalization at the
same schedule, including the given mode becoming the zero origin. -/
theorem fields {U : X→ℝ} (hD : Differentiable ℝ U) (xstar : X)
    {m : ℝ} (hm : 0<m) {L : ℝ≥0}
    (hSC : StrongConvexOn univ m U) (hLip : LipschitzWith L (gradient U))
    (hMode : ∀ x,U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hA : 16*(cut+10)≤A)
    (hBranch : (L:ℝ)/m≤size d ε^cut) :
    let C := actual hD xstar hm hSC hLip hMode hA hBranch
    C.A=A ∧ C.cutoff=cut ∧ C.eps=ε ∧ C.κ=(L:ℝ)/m ∧
      C.U=normalized U xstar L ∧ C.x₀=0 ∧ (∀x,C.U 0≤C.U x) := by
  intro C
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,C.hmode⟩

end
end ColdStartV13.VisitFinalAnalyticData
#print axioms ColdStartV13.VisitFinalAnalyticData.actual
#print axioms ColdStartV13.VisitFinalAnalyticData.fields

#assert_standard_axioms ColdStartV13.VisitFinalAnalyticData.actual
#assert_standard_axioms ColdStartV13.VisitFinalAnalyticData.fields
