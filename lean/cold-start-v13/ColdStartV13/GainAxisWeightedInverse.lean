import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NoncommRing

namespace ColdStartV13.GainAxisWeightedInverse

noncomputable section
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An operator and its adjoint both have the same semidefinite test price. -/
def End (P : E →L[ℝ] E) (H : E→ℝ) (c : ℝ) : Prop :=
  (∀ z, ‖P z‖ ≤ c * H z) ∧ (∀ z, ‖P.adjoint z‖ ≤ c * H z)

theorem End.add {P Q : E →L[ℝ] E} {H : E→ℝ} {p q : ℝ}
    (hP : End P H p) (hQ : End Q H q) : End (P+Q) H (p+q) := by
  constructor
  · intro z
    rw [add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hP.1 _) (hQ.1 _))
  · intro z
    rw [map_add,add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hP.2 _) (hQ.2 _))

theorem End.neg {P : E →L[ℝ] E} {H : E→ℝ} {p : ℝ}
    (hP : End P H p) : End (-P) H p := by
  constructor
  · intro z
    simpa only [neg_apply,norm_neg] using hP.1 z
  · intro z
    simpa only [map_neg,neg_apply,norm_neg] using hP.2 z

/-- Keep the weighted test on the outermost appropriate factor. -/
theorem End.comp {P Q : E →L[ℝ] E} {H : E→ℝ} {p q OP OQ : ℝ}
    (hP : End P H p) (hQ : End Q H q)
    (hOP : ‖P‖ ≤ OP) (hOQ : ‖Q‖ ≤ OQ) :
    (∀ z, ‖P.comp Q z‖ ≤ OP * (q * H z)) ∧
      (∀ z, ‖(P.comp Q).adjoint z‖ ≤ OQ * (p * H z)) := by
  have hp : 0 ≤ OP := (norm_nonneg P).trans hOP
  have hq : 0 ≤ OQ := (norm_nonneg Q).trans hOQ
  constructor
  · intro z
    rw [comp_apply]
    exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_right hOP (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hQ.1 _) hp)
  · intro z
    rw [adjoint_comp,comp_apply]
    have hQA : ‖Q.adjoint‖ ≤ OQ := by simpa using hOQ
    exact ((Q.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hQA (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hP.2 _) hq)

/-- The inverse's affine-free part retains both original endpoint
weights. No test is applied to the transformed direction Jz. -/
theorem inverse_sub_id_end (A J : E →L[ℝ] E) (H : E→ℝ) {a j : ℝ}
    (hAJ : A.comp J = ContinuousLinearMap.id ℝ E) (hJA : J.comp A = ContinuousLinearMap.id ℝ E)
    (hA : End (A-ContinuousLinearMap.id ℝ E) H a) (hJ : ‖J‖ ≤ j) :
    End (J-ContinuousLinearMap.id ℝ E) H (j*a) := by
  have hE₁ : J-ContinuousLinearMap.id ℝ E = -(J.comp (A-ContinuousLinearMap.id ℝ E)) := by
    ext z
    simp only [sub_apply,neg_apply,comp_apply,map_sub,id_apply]
    have he := congrArg (fun L : E →L[ℝ] E=>L z) hJA
    simp only [comp_apply,id_apply] at he
    rw [he,neg_sub]
  have hE₂ : J-ContinuousLinearMap.id ℝ E = -((A-ContinuousLinearMap.id ℝ E).comp J) := by
    ext z
    simp only [sub_apply,neg_apply,comp_apply,id_apply]
    have he := congrArg (fun L : E →L[ℝ] E=>L z) hAJ
    simp only [comp_apply,id_apply] at he
    rw [he,neg_sub]
  have hj : 0≤j := (norm_nonneg J).trans hJ
  constructor
  · intro z
    rw [hE₁,neg_apply,norm_neg,comp_apply,mul_assoc]
    exact ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hA.1 _) hj)
  · intro z
    rw [hE₂,map_neg,neg_apply,norm_neg,adjoint_comp,comp_apply,mul_assoc]
    have hJA' : ‖J.adjoint‖≤j := by simpa using hJ
    exact ((J.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hJA' (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (hA.2 _) hj)

/-- Zeroth ideal W/G clock coefficient before the signed transpose
extension, with the anisotropy preserved on both sides. A is D_W of the
true scalar end map and C its D_x; the centre scaling is carried by c. -/
theorem centre_inverse_product_end (A J C : E →L[ℝ] E) (H : E→ℝ) {a c j OC : ℝ}
    (hAJ : A.comp J = ContinuousLinearMap.id ℝ E) (hJA : J.comp A = ContinuousLinearMap.id ℝ E)
    (hA : End (A-ContinuousLinearMap.id ℝ E) H a) (hC : End C H c) (hJ : ‖J‖ ≤ j)
    (hOC : ‖C‖ ≤ OC)
    (hH : ∀ z, 0 ≤ H z) :
    End (-(J.comp C)) H (c + max ((j+1)*c) (OC*(j*a))) := by
  apply End.neg
  have hE₀ : ‖J-ContinuousLinearMap.id ℝ E‖ ≤ j+1 :=
    (norm_sub_le _ _).trans (add_le_add hJ (ContinuousLinearMap.norm_id_le))
  have hJE := inverse_sub_id_end A J H hAJ hJA hA hJ
  have hh := End.comp hJE hC hE₀ hOC
  have hEC : End ((J-ContinuousLinearMap.id ℝ E).comp C) H (max ((j+1)*c) (OC*(j*a))) := by
    constructor
    · intro z
      exact (hh.1 z).trans (by rw [← mul_assoc]; exact
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hH z))
    · intro z
      exact (hh.2 z).trans (by rw [← mul_assoc]; exact
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hH z))
  have eqC : J.comp C = C+(J-ContinuousLinearMap.id ℝ E).comp C := by
    ext z
    simp only [comp_apply,add_apply,sub_apply,id_apply]
    abel
  rw [eqC]
  exact hC.add hEC

section Derivatives
omit [CompleteSpace E]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Op" => E →L[ℝ] E

/-- Directional first derivative of an operator field. -/
def d (F : X → Op) (x u : X) : Op := fderiv ℝ F x u

/-- Differentiate the first directional derivative in a second direction. -/
def dd (F : X → Op) (x u v : X) : Op := d (fun y => d F y u) x v

private theorem d_mul (F G : X → Op) (x u : X)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    d (fun y => F y * G y) x u = F x * d G x u + d F x u * G x := by
  change fderiv ℝ (fun y => (F y).comp (G y)) x u = _
  rw [fderiv_clm_comp hF hG]
  rfl

private theorem smooth_d (F : X → Op) (hF : ContDiff ℝ 2 F) (u : X) :
    ContDiff ℝ 1 (fun y => d F y u) :=
  (hF.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem dd_comp (L S : X → Op) (x u v : X) (hL : ContDiff ℝ 2 L) (hS : ContDiff ℝ 2 S) :
    dd (fun y => (L y).comp (S y)) x u v =
      ((L x).comp (dd S x u v) + (d L x v).comp (d S x u)) +
      ((d L x u).comp (d S x v) + (dd L x u v).comp (S x)) := by
  have l := hL.differentiable (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)
  have s := hS.differentiable (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)
  have lu := (smooth_d L hL u).differentiable one_ne_zero
  have su := (smooth_d S hS u).differentiable one_ne_zero
  unfold dd
  rw [show (fun y => d (fun z => (L z).comp (S z)) y u) =
      (fun y => L y * d S y u + d L y u * S y) from
        funext (fun y => d_mul L S y u (l y) (s y))]
  let P := fun y => L y * d S y u
  let Q := fun y => d L y u * S y
  change fderiv ℝ (fun y => P y + Q y) x v = _
  have hP : DifferentiableAt ℝ P x := (l x).mul (su x)
  have hQ : DifferentiableAt ℝ Q x := (lu x).mul (s x)
  rw [fderiv_fun_add hP hQ, add_apply]
  change d P x v + d Q x v = _
  rw [show d P x v = _ from d_mul L (fun y => d S y u) x v (l x) (su x),
    show d Q x v = _ from d_mul (fun y => d L y u) S x v (lu x) (s x)]
  rfl

/-- Differentiate the two-sided inverse identity, retaining the operator order. -/
theorem moving_inverse_derivative (A J : X → Op) (x u : X)
    (hA : DifferentiableAt ℝ A x) (hJ : DifferentiableAt ℝ J x)
    (hAJ : ∀ w, (A w).comp (J w) = ContinuousLinearMap.id ℝ E)
    (hJA : ∀ w, (J w).comp (A w) = ContinuousLinearMap.id ℝ E) :
    d J x u = -(((J x).comp (d A x u)).comp (J x)) := by
  have h : J x * d A x u + d J x u * A x = 0 := by
    rw [← d_mul J A x u hJ hA, show (fun y => J y * A y) = (fun _ => 1) from funext hJA]
    simp [d]
  have hprod : A x * J x = 1 := hAJ x
  change d J x u = -(J x * d A x u * J x)
  have hh : (J x * d A x u + d J x u * A x) * J x = 0 := by rw [h, zero_mul]
  rw [add_mul, mul_assoc (d J x u) (A x), hprod, mul_one] at hh
  exact eq_neg_of_add_eq_zero_right hh

theorem moving_inverse_second_derivative (A J : X → Op) (x u v : X)
    (hA : ContDiff ℝ 2 A) (hJ : ContDiff ℝ 2 J)
    (hAJ : ∀ w, (A w).comp (J w) = ContinuousLinearMap.id ℝ E)
    (hJA : ∀ w, (J w).comp (A w) = ContinuousLinearMap.id ℝ E) :
    dd J x u v =
      ((((J x).comp (d A x v)).comp (J x)).comp ((d A x u).comp (J x)) +
      ((((J x).comp (d A x u)).comp (J x)).comp ((d A x v).comp (J x)))) -
      (((J x).comp (dd A x u v)).comp (J x)) := by
  have a := hA.differentiable (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)
  have j := hJ.differentiable (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)
  have au := (smooth_d A hA u).differentiable one_ne_zero
  unfold dd
  rw [show (fun y => d J y u) = (fun y => -(J y * d A y u * J y)) from
    funext (fun y => moving_inverse_derivative A J y u (a y) (j y) hAJ hJA)]
  have hn : d (fun y => -(J y * d A y u * J y)) x v =
      -d (fun y => J y * d A y u * J y) x v := by
    unfold d
    rw [fderiv_fun_neg, neg_apply]
  let P := fun y => J y * d A y u
  have hP : DifferentiableAt ℝ P x := (j x).mul (au x)
  rw [hn, d_mul P J x v hP (j x), d_mul J (fun y => d A y u) x v (j x) (au x),
    moving_inverse_derivative A J x v (a x) (j x) hAJ hJA]
  change -(J x * d A x u * (-(J x * d A x v * J x)) +
    (J x * d (fun y => d A y u) x v + (-(J x * d A x v * J x)) * d A x u) * J x) =
    J x * d A x v * J x * (d A x u * J x) +
      J x * d A x u * J x * (d A x v * J x) - J x * d (fun y => d A y u) x v * J x
  noncomm_ring

end Derivatives

end
end ColdStartV13.GainAxisWeightedInverse
