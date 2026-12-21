import ColdStartV13.VisitStackScalarColumn
import ColdStartV13.VisitStackRoutedSmall

namespace ColdStartV13.VisitStackScalarRouting
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackArrayScale
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarRead {n : ℕ} (R : Radii n) (P : Program E n) (v : Array ℝ n) : Reads ℝ n :=
  readInputs (scalarProgram (scaled R P)) 0 (forward R v) (forward R v)

/-- Original routed input of the actual single spatial test column.
The initial selected direction and both repeated-insertion paths
use exactly the same coefficient array and radius normalization. -/
theorem pure_route_column {n : ℕ} (R : Radii n) (P : Program E n) (v : Array ℝ n) (z : E) :
    ((La (scaled R P)+Lb (scaled R P)).comp (forward R)) (colArray v z) =
      colReads (scalarRead R P v) z := by
  let p := scaled R P
  have hr := reads_column p 0 (forward R v) (forward R v) z
  rw [zero_smul,←forward_column] at hr
  have he := routed_exact p 0 (forward R (colArray v z)) (forward R (colArray v z))
  rw [map_zero,zero_add] at he
  exact he.symm.trans hr

theorem scalarRead_bound {n : ℕ} (R : Radii n) (P : Program E n)
    (hR : unitRadii R) (hP : weightsOk (scaled R P)) (v : Array ℝ n) :
    ‖scalarRead R P v‖≤(2+2*(n:ℝ))*‖v‖ := by
  let p := scalarProgram (scaled R P)
  let S : Array ℝ n→L[ℝ]Array ℝ n := forward R
  have h₁ := inputs_bound p (scalar_weights (scaled R P) hP) 0 (S v) (S v)
  have hS := (S.le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (forward_norm_le (E:=ℝ) R hR) (norm_nonneg v)).trans_eq (one_mul _))
  change ‖readInputs p 0 (S v) (S v)‖≤_
  rw [←allReads_eq]
  have hR₀ : ‖((0:ℝ),S v,S v)‖=‖S v‖ := by
    simp only [Prod.norm_def,norm_zero,max_self,max_eq_right (norm_nonneg _)]
  rw [hR₀] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left hS (by positivity))

#print axioms pure_route_column
#print axioms scalarRead_bound
end
end ColdStartV13.VisitStackScalarRouting
