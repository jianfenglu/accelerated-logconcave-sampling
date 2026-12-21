import ColdStartV13.ProxEllipsoid

/-!
# Zero-noise midpoint tests and the deterministic geometric certificate

The terminal inner scale and safe cut come from Lemma C.8 and (C.53) in
Ou–Wang (arXiv:2609.12590) with known mode exactly zero. A cut depends
only on one midpoint gradient, not on evaluating the potential.
-/

namespace ColdStartV13.RoundingMidpoints

open Set InnerProductSpace Metric
open ColdStartV13.ProxEllipsoid
open scoped RealInnerProductSpace BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

def basisVector (i : Fin (Module.finrank ℝ E)) (sign : Bool) : E :=
  if sign then stdOrthonormalBasis ℝ E i else -(stdOrthonormalBasis ℝ E i)

def vertexScale (E : Type*) [AddCommGroup E] [Module ℝ E] : ℝ :=
  1/(8*(Module.finrank ℝ E : ℝ))

def midpoint (S : Ellipsoid E) (i : Fin (Module.finrank ℝ E)) (sign : Bool) : E :=
  (1/2 : ℝ) • (S.center+vertexScale E • S.factor (basisVector i sign))

def innerCenter (S : Ellipsoid E) : E := (1/10 : ℝ) • S.center

def innerFactor (S : Ellipsoid E) : E →L[ℝ] E :=
  (vertexScale E/(10*Real.sqrt (Module.finrank ℝ E))) • S.factor

def sublevel (F : E → ℝ) : Set E := {x | F x ≤ 1}

omit [CompleteSpace E] in
theorem basisVector_unit (i : Fin (Module.finrank ℝ E)) (sign : Bool) : ‖basisVector (E:=E) i sign‖ = 1 := by
  cases sign <;> simp [basisVector,(stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one]

omit [CompleteSpace E] in
/-- The normalized crosspolytope contains the Euclidean ball of radius
1/√d. Formally, any convex set containing ± all the basis vectors contains
every x/√d, ‖x‖≤1. -/
theorem crosspolytope_ball (hd : 1 ≤ Module.finrank ℝ E) {C : Set E} (hC : Convex ℝ C)
    (hV : ∀ i b, basisVector (E:=E) i b ∈ C) (x : E) (hx : ‖x‖ ≤ 1) :
    (Real.sqrt (Module.finrank ℝ E))⁻¹ • x ∈ C := by
  classical
  let d := Module.finrank ℝ E
  let D : ℝ := d
  let B := stdOrthonormalBasis ℝ E
  let c := fun i : Fin d => (B.repr x) i
  let n := Real.sqrt D
  have hdR : (1:ℝ) ≤ D := by unfold D d; exact_mod_cast hd
  have hn : 0 < n := by unfold n; positivity
  let i : Fin d := ⟨0,by unfold d; omega⟩
  have h0 : (0:E) ∈ C := by
    have h := hC (hV i true) (hV i false) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1/2:ℝ)+(1/2)=1)
    simpa [basisVector,smul_neg,add_neg_cancel] using h
  have hs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d)) (fun _ => (1:ℝ)) (fun i => |c i|)
  have hs' : (∑ i, |c i|) ≤ n*‖x‖ := by
    have hnorm : (∑ i, (c i)^2) = ‖x‖^2 := by
      simpa only [c, B.repr_apply_apply, Real.norm_eq_abs,sq_abs] using B.sum_sq_norm_inner_right x
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,sq_abs,hnorm,Real.sqrt_sq (norm_nonneg x)] using hs
  have hw : (∑ i, |c i|/n) ≤ 1 := by
    rw [← Finset.sum_div]
    exact (div_le_one hn).2 (hs'.trans (mul_le_of_le_one_right hn.le hx))
  let w : Option (Fin d) → ℝ := fun o =>
    o.elim (1-∑ i, |c i|/n) (fun i => |c i|/n)
  let v : Option (Fin d) → E := fun o =>
    o.elim 0 (fun i => basisVector i (decide (0 ≤ c i)))
  have hW (j : Option (Fin d)) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr hw
    | some i => exact div_nonneg (abs_nonneg _) hn.le
  have hsum : (∑ i, w i) = 1 := by rw [Fintype.sum_option]; dsimp only [w,Option.elim]; ring
  have hValid (j : Option (Fin d)) : v j ∈ C := by
    cases j with
    | none => exact h0
    | some i => exact hV i _
  have hm := hC.sum_mem (fun j _ => hW j) hsum (fun j _ => hValid j)
  rw [Fintype.sum_option] at hm
  have hpoint (i : Fin d) : w (some i) • v (some i) = n⁻¹ • (c i • B i) := by
    by_cases h : 0 ≤ c i
    · simp only [w,v,Option.elim,basisVector,decide_eq_true h,ite_true,abs_of_nonneg h]
      rw [smul_smul,div_eq_inv_mul]
    · simp only [w,v,Option.elim,basisVector,decide_eq_false h,Bool.false_eq_true,ite_false,abs_of_neg (lt_of_not_ge h)]
      rw [smul_neg,← neg_smul,smul_smul]
      congr 1
      rw [neg_div,neg_neg,div_eq_inv_mul]
  rw [show v none = 0 from rfl,smul_zero,zero_add] at hm
  simp_rw [hpoint,← Finset.smul_sum] at hm
  have hr : (∑ i, c i • B i) = x := B.sum_repr x
  rwa [hr] at hm

omit [FiniteDimensional ℝ E] in
/-- The gradient score bounds the actual energy from above. -/
theorem midpoint_score_energy {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (z : E) :
    F z ≤ inner ℝ (gradient F z) z := by
  have h := strong_tangent (strongConvexOn_zero.mpr hF) hD z (0:E)
  rw [h0,zero_div,zero_mul,add_zero,zero_sub,map_neg,← toDual_gradient] at h
  change F z-inner ℝ (gradient F z) z ≤ 0 at h
  linarith only [h]

/-- All low true midpoint scores give an explicit normalized inner
ellipsoid, with precisely the center and factor used by the manuscript. -/
theorem midpoint_inner_certificate {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hD : Differentiable ℝ F) (h0 : F 0 = 0) (hd : 1 ≤ Module.finrank ℝ E)
    (S : Ellipsoid E) (hscore : ∀ i b, inner ℝ (gradient F (midpoint S i b)) (midpoint S i b) ≤ 4)
    (x : E) (hx : ‖x‖ ≤ 1) :
    F (innerCenter S+innerFactor S x) ≤ 1 := by
  let A := fun y : E => (1/10 : ℝ) • S.center+(vertexScale E/10) • S.factor y
  let C : Set E := {y | F (A y) ≤ 1}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change F (A (a • x+b • y)) ≤ 1
    have hA : A (a • x+b • y) = a • A x+b • A y := by
      unfold A
      rw [map_add,map_smul,map_smul]
      conv_rhs => rw [smul_add,smul_add]
      calc
        _ = (a+b) • ((1/10:ℝ) • S.center)+a • ((vertexScale E/10) • S.factor x)+
              b • ((vertexScale E/10) • S.factor y) := by rw [hab,one_smul]; module
        _ = _ := by module
    rw [hA]
    have hh := hF.2 (mem_univ (A x)) (mem_univ (A y)) ha hb hab
    have hx' : F (A x) ≤ 1 := hx
    have hy' : F (A y) ≤ 1 := hy
    change F (a • A x+b • A y) ≤ a*F (A x)+b*F (A y) at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hy' hb,hab])
  have hV (i : Fin (Module.finrank ℝ E)) (b : Bool) : basisVector (E:=E) i b ∈ C := by
    change F (A (basisVector i b)) ≤ 1
    let z := midpoint S i b
    have he : A (basisVector i b) = (1/5 : ℝ) • z+(4/5 : ℝ) • (0:E) := by
      unfold A z midpoint
      module
    rw [he]
    have hz := (midpoint_score_energy hF hD h0 z).trans (hscore i b)
    have h := hF.2 (mem_univ z) (mem_univ (0:E)) (by norm_num : (0:ℝ) ≤ 1/5)
      (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (1/5:ℝ)+4/5=1)
    change _ ≤ (1/5)*F z+(4/5)*F 0 at h
    exact h.trans (by rw [h0]; linarith only [hz])
  have hh := crosspolytope_ball hd hC hV x hx
  change F (A ((Real.sqrt (Module.finrank ℝ E))⁻¹ • x)) ≤ 1 at hh
  have he : A ((Real.sqrt (Module.finrank ℝ E))⁻¹ • x) = innerCenter S+innerFactor S x := by
    unfold A innerCenter innerFactor
    simp only [map_smul,smul_apply,smul_smul,div_eq_mul_inv]
    congr 2
    ring
  rwa [he] at hh

/-- Any high midpoint score gives a valid shallow normal: while the
actual gradient is queried at the midpoint, the cut through its
doubled vertex already contains every point of the protected set. -/
theorem midpoint_cut_certificate {F : E → ℝ} (hF : ConvexOn ℝ univ F)
    (hD : Differentiable ℝ F) (hmin : ∀ x, 0 ≤ F x) (S : Ellipsoid E)
    (i : Fin (Module.finrank ℝ E)) (b : Bool)
    (hs : 4 < inner ℝ (gradient F (midpoint S i b)) (midpoint S i b)) :
    let g := gradient F (midpoint S i b)
    g ≠ 0 ∧ ∀ x ∈ sublevel F, inner ℝ g (x-S.center) ≤
      vertexScale E*‖S.factor.adjoint g‖ := by
  intro g
  let z := midpoint S i b
  have hg : g ≠ 0 := by
    intro hg
    change 4 < inner ℝ g z at hs
    rw [hg,inner_zero_left] at hs
    linarith
  refine ⟨hg,?_⟩
  intro x hx
  have h := strong_tangent (strongConvexOn_zero.mpr hF) hD z x
  rw [zero_div,zero_mul,add_zero,← toDual_gradient] at h
  change F z + inner ℝ g (x-z) ≤ F x at h
  have hx' : F x ≤ 1 := hx
  have hs' : 4 < inner ℝ g z := hs
  have hn : inner ℝ g (x-(2:ℝ) • z) ≤ 0 := by
    rw [inner_sub_right,real_inner_smul_right]
    rw [inner_sub_right] at h
    linarith only [h,hx',hmin z,hs']
  have hsplit : x-S.center = (x-(2:ℝ) • z)+vertexScale E • S.factor (basisVector i b) := by
    unfold z midpoint
    module
  rw [hsplit,inner_add_right,real_inner_smul_right,← S.factor.adjoint_inner_left]
  have hb : inner ℝ (S.factor.adjoint g) (basisVector i b) ≤ ‖S.factor.adjoint g‖ := by
    simpa only [basisVector_unit,mul_one] using real_inner_le_norm (S.factor.adjoint g) (basisVector i b)
  have hγ : 0 ≤ vertexScale E := by unfold vertexScale; positivity
  linarith only [hn,mul_le_mul_of_nonneg_left hb hγ]

end
end ColdStartV13.RoundingMidpoints
