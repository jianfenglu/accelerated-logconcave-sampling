import ColdStartV13.VisitStackRoutedSmall
import ColdStartV13.VisitStackFlatRows

namespace ColdStartV13.VisitStackRoutedEnergy
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackRoutedSmall
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackRawObservedEquation
open scoped NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "Z" => V (Idx n×Fin d)
local notation "R" => Reads E n

/-- Absorb once in chronological max norm, then use exact squared row
energy. Only the number of *rows*, not spatial or noise dimension,
appears in the flattening. -/
theorem absorb_flat_energy (T : A→L[ℝ]A) (hT : ‖T‖≤1/4) (w g : A)
    (h : w=g+T w) :
    ‖(flatten (d:=d)) w‖^2≤4*(2*(n:ℝ)+1)*‖(flatten (d:=d)) g‖^2 := by
  have h0 : ‖w‖≤‖g‖+‖T w‖ := by
    calc
      _ = ‖g+T w‖ := congrArg norm h
      _ ≤ _ := norm_add_le _ _
  have h1 := (T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg w))
  have h2 : ‖w‖≤2*‖g‖ := by linarith only [h0,h1,norm_nonneg g,norm_nonneg w]
  have h3 := (norm_nonneg (flatten w))
  have h4 := (flatten_norm_bounds (d:=d) w).2.trans
    (mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left (flatten_norm_bounds (d:=d) g).1 (by norm_num)))
      (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ h3 h4 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- The lift for the actual physical Gaussian direction satisfies
the energy estimate with the exact routed primitive H₀read source.
The chart and its row map come from the same chronological program. -/
theorem vertical_native (P : Program E n) {B : NNReal}
    (hr : smooth 1 P) (hw : weightsOk P) (hb : smallBlocks B P)
    (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4) (x : E) (a v : A) :
    let J := fderiv ℝ (fun b=>observedArray P (x,b)) a
    let D := fderiv ℝ (readCorrection P) (readInputs P x a (observedArray P (x,a)))
    let w := J v-v
    ‖(flatten (d:=d)) w‖^2≤4*(2*(n:ℝ)+1)*‖(flatten (d:=d)) (D ((La P+Lb P) v))‖^2 := by
  intro J D w
  have eq := actual_vertical_equation P hr x a v
  have ht := true_coupling_small P hw hb cap (readInputs P x a (observedArray P (x,a)))
  exact absorb_flat_energy (D.comp (Lb P)) ht w _ eq

/-- The same actual primitive coupling absorbs the derivative of the
lift, even if the independent variable is fixed-position chart space.
The right side differentiates the primitive field and tests the full
routed column; no other mixed terms are discarded. -/
theorem derivative_native {X J : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype J] (e : OrthonormalBasis J ℝ X)
    (P : Program E n) {B : NNReal}
    (hw : weightsOk P) (hb : smallBlocks B P) (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4)
    (r : X→R) (W : X→A) (v : A) {x : X}
    {D' : X→L[ℝ](R→L[ℝ]A)} {W' : X→L[ℝ]A}
    (hD : HasFDerivAt (fun x=>fderiv ℝ (readCorrection P) (r x)) D' x)
    (hW : HasFDerivAt W W' x)
    (heq : ∀ z,W z=fderiv ℝ (readCorrection P) (r z) ((La P+Lb P) v+Lb P (W z))) :
    hsSq e ((flatten (d:=d)).comp W')≤4*(2*(n:ℝ)+1)*
      hsSq e (((flatten (d:=d)).comp (ContinuousLinearMap.apply ℝ A
        ((La P+Lb P) v+Lb P (W x)))).comp D') := by
  unfold hsSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [comp_apply,apply_apply]
  have hT := true_coupling_small P hw hb cap (r x)
  exact absorb_flat_energy _ hT _ _
    (derivative_equation (La P) (Lb P) _ W v hD hW heq (e i))

#print axioms vertical_native
#print axioms derivative_native
end
end ColdStartV13.VisitStackRoutedEnergy
