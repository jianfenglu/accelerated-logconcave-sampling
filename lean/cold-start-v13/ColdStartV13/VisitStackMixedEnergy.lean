import ColdStartV13.VisitStackRoutedEnergy
import ColdStartV13.VisitStackMixedChronology
import ColdStartV13.VisitStackRowEnergyGlue

namespace ColdStartV13.VisitStackMixedEnergy
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackRawObservedEquation ColdStartV13.VisitStackRoutedEnergy
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackMixedCorrection
open ColdStartV13.VisitStackMixedChronology ColdStartV13.VisitStackRowEnergyGlue
open scoped NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "R" => Reads E n

/-- True unscaled directional energy. The ancestor route reads
scaled observed arrays, but the small-factor estimate does not
multiply by an inverse radius on displacement. -/
theorem native_forward (s : Radii n) (P : Program E n) {B : NNReal}
    (hs : unitRadii s) (hp : smooth 1 P) (hw : weightsOk (scaled s P))
    (hb : mixedBlocks B s P) (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4)
    (x : E) (a v : A) :
    let p := scaled s P
    let L₀ := (La p).comp (forward s)
    let L₁ := (Lb p).comp (forward s)
    let F := observedArray P
    let J := fderiv ℝ (fun b=>F (x,b)) a
    let z := routed (Lx p) L₀ L₁ F (x,a)
    let D := fderiv ℝ (primitive s P) z
    let w := J v-v
    ‖(flatten (d:=d)) w‖^2≤4*(2*(n:ℝ)+1)*‖(flatten (d:=d)) (D ((L₀+L₁) v))‖^2 := by
  intro p L₀ L₁ F J z D w
  have h := derivative_native_equation s P hp ((primitive_reg s P hp).differentiable one_ne_zero) x a v
  have ht := mixed_coupling_small s P hs hw hb cap z
  exact absorb_flat_energy (D.comp L₁) ht w _ h

/-- Conversion of the native first derivative bound into the price
for testing the Hessian on the full chronological column. An
unrelated Hessian source is not substituted for the genuine row. -/
theorem hessian_route_price {Y I : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype I]
    (H : I→R→L[ℝ]Y) (L₀ L₁ : A→L[ℝ]R)
    (v w : A) {M C H₀ : ℝ} (hM : 0≤M) (hW : ‖flatten (d:=d) w‖^2≤C*H₀)
    (hV : curvatureEnergy H ((L₀+L₁) v)≤H₀)
    (hU : ∀ v,curvatureEnergy H v≤M*‖v‖^2) :
    curvatureEnergy H ((L₀+L₁) v+L₁ w) ≤ (2+2*M*‖L₁‖^2*C)*H₀ := by
  have h := curvature_route H ((L₀+L₁) v) (L₁ w) hU
  have haux := (norm_nonneg (L₁ w))
  have hn := (L₁.le_opNorm w).trans (mul_le_mul_of_nonneg_left
    (flatten_norm_bounds (d:=d) w).1 (norm_nonneg L₁))
  have hsq := (pow_le_pow_left₀ haux hn 2).trans_eq (mul_pow _ _ 2)
  calc
    _ ≤ 2*curvatureEnergy H ((L₀+L₁) v)+2*M*‖L₁ w‖^2 := h
    _ ≤ 2*H₀+2*M*(‖L₁‖^2*‖flatten (d:=d) w‖^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hV (by norm_num))
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    _ ≤ 2*H₀+2*M*(‖L₁‖^2*(C*H₀)) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hW (sq_nonneg ‖L₁‖)) (show 0≤2*M by positivity))
    _ = _ := by ring

#print axioms native_forward
#print axioms hessian_route_price
end
end ColdStartV13.VisitStackMixedEnergy
