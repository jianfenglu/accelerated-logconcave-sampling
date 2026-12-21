import ColdStartV13.VisitCoefficientScoreMotion
import ColdStartV13.VisitCoefficientLieDivergence
import ColdStartV13.VisitCoefficientSourceBochner
/-! §6.2 increasing one coefficient: pointwise material differentiation
of B minus the actual source adjoint for any row of a fixed block map.
No flow, divergence cancellation or adjoint identity is imposed. -/
namespace ColdStartV13.VisitCoefficientMaterialAdjoint
open MeasureTheory Filter
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScoreMotion ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.ClockWeightedDivergence
open scoped Topology
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

def residual (μ : Measure X) (β : ℝ) (e : Fin m→ℝ) (B : Y→ℝ) (N : Y→Y) (x : Y) :=
  B x-rowAdjoint (arrayV μ β e) N x

def correctedRow (μ : Measure X) (β : ℝ) (e h : Fin m→ℝ) (N : Y→Y) (x : Y) : Y :=
  fderiv ℝ N x (velocity μ β e h x) -
    lift h (Q μ β (normalizedRead β e x) ((lift e).adjoint (N x)))

theorem corrected_eq (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : β^2<1)
    (e h : Fin m→ℝ) (N : Y→Y) : correctedRow μ β e h N = bracket (velocity μ β e h) N := by
  funext x
  unfold correctedRow bracket
  rw [show fderiv ℝ (velocity μ β e h) x (N x) = _ from velocity_spatial_derivative μ hb e h x (N x)]

theorem actual_material_adjoint (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ}
    (hb : β^2<1) (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ)
    (he : ∀ i, HasDerivAt (fun s => e s i) (h i) t)
    (hn : ∀ᶠ s in 𝓝 t, (∑ i, e s i^2)=β^2)
    (B : Y→ℝ) (hB : Differentiable ℝ B) (N : Y→Y) (hN : ContDiff ℝ 2 N) (x : Y) :
    let w := velocity μ β (e t) h
    deriv (fun s => residual μ β (e s) B N x) t +
      fderiv ℝ (residual μ β (e t) B N) x (w x) =
      fderiv ℝ B x (w x) - rowAdjoint (arrayV μ β (e t)) (correctedRow μ β (e t) h N) x := by
  intro w
  let P := arrayV (d:=d) μ β (e t)
  have hp : ContDiff ℝ 2 P := actual_C2 μ hb _
  have hw : ContDiff ℝ 2 w := velocity_C2 μ hb _ _
  have ho := m_perp_dot h he hn
  have hstar : rowAdjoint P w = fun y => inner ℝ (w y) y := by
    funext y
    unfold rowAdjoint
    rw [potential_space μ hb (e t) h ho y,velocity_divergence_zero μ hb (e t) h ho y,sub_zero]
  have hd := directional_row_adjoint P w N hp hw hN x
  rw [hstar] at hd
  have htime := (((score_direction_time μ hb e h he x (N x)).sub_const (divergence N x)).const_sub (B x)).deriv
  have htest : deriv (fun s => residual μ β (e s) B N x) t =
      fderiv ℝ (fun y => inner ℝ (w y) y) x (N x) := by
    simpa only [residual,rowAdjoint,neg_neg] using htime
  have hRd : DifferentiableAt ℝ (rowAdjoint P N) x := by
    have ha := ((hp.fderiv_right (m:=1) (by norm_num)).differentiable_one x).clm_apply
      (hN.differentiable (by norm_num) x)
    have hb := (traceOp (E:=Y)).differentiableAt.comp x ((hN.fderiv_right (m:=1)
      (by norm_num)).differentiable_one x)
    exact ha.sub hb
  rw [htest,corrected_eq μ hb]
  have hsp := ((hB x).hasFDerivAt.sub hRd.hasFDerivAt).fderiv
  rw [show fderiv ℝ (residual μ β (e t) B N) x = _ from hsp]
  change _ + (fderiv ℝ B x (w x)-fderiv ℝ (rowAdjoint P N) x (w x)) =
    fderiv ℝ B x (w x) - rowAdjoint P (bracket w N) x
  linarith only [hd]

end
end ColdStartV13.VisitCoefficientMaterialAdjoint
#print axioms ColdStartV13.VisitCoefficientMaterialAdjoint.actual_material_adjoint
