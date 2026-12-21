import ColdStartV13.MoreauFallback
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gradient-only proximal ellipsoid certificates

V13 Proposition (condition), the prox approximation problem. The cut
is defined exclusively by the gradient; for every nonterminal iterate
it retains a fixed ball centered at the exact minimizing point. The
central ellipsoid update is expressed as a rank-one update of its
linear factor, allowing exact arithmetic and one square root.
-/

namespace ColdStartV13.ProxEllipsoid

open Set Metric InnerProductSpace
open scoped RealInnerProductSpace NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A differentiable strongly convex function lies above each
quadratic tangent, without a C² hypothesis. -/
theorem strong_tangent {F : E → ℝ} {m : ℝ}
    (hF : StrongConvexOn univ m F) (hd : Differentiable ℝ F) (x y : E) :
    F x + fderiv ℝ F x (y-x) + m/2 * ‖y-x‖^2 ≤ F y := by
  let v := y-x
  let G := fun z : E => F z - m/2*‖z‖^2
  let f := fun t : ℝ => G (x+t • v)
  have hG : ConvexOn ℝ univ G := strongConvexOn_iff_convex.mp hF
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ a b ha hb hab
    have hh := hG.2 (Set.mem_univ (x+s • v)) (Set.mem_univ (x+t • v)) ha hb hab
    change G (x+(a*s+b*t) • v) ≤ a • G (x+s • v)+b • G (x+t • v)
    have he : x+(a*s+b*t) • v = a • (x+s • v)+b • (x+t • v) := by
      calc
        _ = (a+b) • x+(a*s+b*t) • v := by rw [hab, one_smul]
        _ = _ := by module
    rw [he]
    exact hh
  have hx : HasFDerivAt G (fderiv ℝ F x - m • innerSL ℝ x) x := by
    convert (hd x).hasFDerivAt.sub ((hasFDerivAt_id x).norm_sq.const_mul (m/2)) using 1
    · rfl
    · ext z
      simp only [sub_apply, smul_apply, smul_eq_mul, id_eq, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      ring
  have hline : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hfd : HasDerivAt f (fderiv ℝ F x v - m*inner ℝ x v) 0 := by
    change HasDerivAt f ((fderiv ℝ F x - m • innerSL ℝ x) v) 0
    have hx' : HasFDerivAt G (fderiv ℝ F x - m • innerSL ℝ x) (x+(0:ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hx
    exact hx'.comp_hasDerivAt 0 hline
  have hh := hf.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hfd
  rw [slope_def_field] at hh
  simp only [f, zero_smul, add_zero, one_smul, sub_zero, div_one] at hh
  have he : x+v = y := add_sub_cancel x y
  rw [he] at hh
  dsimp only [G, v] at hh
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hh
  rw [norm_sub_sq_real, real_inner_comm x y]
  linarith only [hh]

/-- Unit strong convexity implies the exact monotonicity certificate
for the tested oracle gradients. -/
theorem strong_gradient_monotone [CompleteSpace E] {F : E → ℝ} {m : ℝ}
    (hF : StrongConvexOn univ m F) (hd : Differentiable ℝ F) (x y : E) :
    m*‖y-x‖^2 ≤ inner ℝ (gradient F y - gradient F x) (y-x) := by
  have h₁ := strong_tangent hF hd x y
  have h₂ := strong_tangent hF hd y x
  rw [show x-y = -(y-x) by module, norm_neg, map_neg] at h₂
  rw [inner_sub_left, inner_gradient_left, inner_gradient_left]
  linarith only [h₁, h₂]

theorem gradient_at_mode_zero [CompleteSpace E] {F : E → ℝ}
    (p : E) (hmode : ∀ y, F p ≤ F y) : gradient F p = 0 := by
  have hm : IsLocalMin F p := Filter.Eventually.of_forall hmode
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_zero, hm.fderiv_eq_zero]

/-- Residual enclosure on every execution: the norm of a single
gradient bounds the distance to the exact proximal point. -/
theorem gradient_distance [CompleteSpace E] {F : E → ℝ} {m : ℝ}
    (hF : StrongConvexOn univ m F) (hd : Differentiable ℝ F) (hm : 0 < m)
    (p y : E) (hmode : ∀ z, F p ≤ F z) :
    ‖y-p‖ ≤ ‖gradient F y‖/m := by
  have h := strong_gradient_monotone hF hd p y
  rw [gradient_at_mode_zero p hmode, sub_zero] at h
  have hineq := h.trans (real_inner_le_norm (gradient F y) (y-p))
  by_cases ht : y = p
  · simp [ht, div_nonneg (norm_nonneg _) hm.le]
  have hp : 0 < ‖y-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht)
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hineq]

/-- For all nonterminal gradients the center cut keeps the entire
ball of radius mη/L², not just the minimizing point. -/
theorem gradient_center_cut [CompleteSpace E] {F : E → ℝ} {m L η : ℝ}
    (hF : StrongConvexOn univ m F) (hd : Differentiable ℝ F) (hm : 0 < m)
    (hL : 0 < L) (hLip : ∀ y z, ‖gradient F y - gradient F z‖ ≤ L*‖y-z‖)
    (p y : E) (hmode : ∀ z, F p ≤ F z) (hη : η ≤ ‖gradient F y‖)
    (z : E) (hz : ‖z-p‖ ≤ m*η/L^2) :
    inner ℝ (gradient F y) (z-y) ≤ 0 := by
  let g := gradient F y
  have hgLip := hLip y p
  rw [gradient_at_mode_zero p hmode, sub_zero] at hgLip
  have hdist : ‖g‖/L ≤ ‖y-p‖ := (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hgLip)
  have hq := pow_le_pow_left₀ (div_nonneg (norm_nonneg g) hL.le) hdist 2
  have hm0 := strong_gradient_monotone hF hd p y
  rw [gradient_at_mode_zero p hmode, sub_zero] at hm0
  have hsep : m*(‖g‖/L)^2 ≤ inner ℝ g (y-p) :=
    (mul_le_mul_of_nonneg_left hq hm.le).trans hm0
  have hb : inner ℝ g (z-p) ≤ m*(‖g‖/L)^2 := by
    refine (real_inner_le_norm g (z-p)).trans
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ?_)
    have hc := mul_le_mul_of_nonneg_left hη (norm_nonneg g)
    rw [div_pow]
    calc
      ‖g‖*(m*η/L^2) = (m/L^2)*(‖g‖*η) := by ring
      _ ≤ (m/L^2)*(‖g‖*‖g‖) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = m*(‖g‖^2/L^2) := by ring
  change inner ℝ g (z-y) ≤ 0
  rw [show z-y = (z-p)-(y-p) by module, inner_sub_right]
  exact sub_nonpos.mpr (hb.trans hsep)


/-- Linear stretch with perpendicular factor a and axial factor b. -/
def axialMap (u : E) (a b : ℝ) : E →L[ℝ] E :=
  a • ContinuousLinearMap.id ℝ E + (b-a) • rankOne ℝ u u

theorem axialMap_apply (u x : E) (a b : ℝ) :
    axialMap u a b x = a • x + ((b-a)*inner ℝ u x) • u := by
  simp only [axialMap, add_apply, smul_apply, ContinuousLinearMap.id_apply, rankOne_apply, smul_smul]

def centralAlpha (n : ℝ) : ℝ := n / Real.sqrt (n^2-1)
def centralBeta (n : ℝ) : ℝ := n/(n+1)
def centralShift (n : ℝ) : ℝ := (n+1)⁻¹

/-- Exact unit-ball containment of the central half ellipsoid.
The witness uses the explicit inverses of its two axial factors. -/
theorem central_half_ball {n : ℝ} (hn : 2 ≤ n) (u x : E) (hu : ‖u‖ = 1)
    (hx : ‖x‖ ≤ 1) (hs : inner ℝ u x ≤ 0) :
    ∃ y : E, ‖y‖ ≤ 1 ∧
      axialMap u (centralAlpha n) (centralBeta n) y = x+centralShift n • u := by
  let s := inner ℝ u x
  let v := x-s • u
  let a := centralAlpha n
  let b := centralBeta n
  let e := centralShift n
  have hn0 : 0 < n := by linarith
  have hs0 : s ≤ 0 := hs
  have hs1 : -1 ≤ s := by
    have h := abs_real_inner_le_norm u x
    rw [hu, one_mul, abs_le] at h
    exact (neg_le_neg hx).trans h.1
  have hp : 0 < n^2-1 := by nlinarith only [hn, sq_nonneg (n-2)]
  have hNp : 0 < n+1 := by positivity
  have ha : 0 < a := div_pos hn0 (Real.sqrt_pos.mpr hp)
  have hb : 0 < b := div_pos hn0 hNp
  have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have ho : inner ℝ u v = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, ← show s = inner ℝ u x from rfl,
      hu', mul_one, sub_self]
  have hv : ‖v‖^2 = ‖x‖^2-s^2 := by
    rw [show v = x-s • u from rfl, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, hu, one_pow, mul_one, real_inner_smul_right,
      real_inner_comm u x]
    change ‖x‖^2 - 2*(s*s) + s^2 = ‖x‖^2-s^2
    ring
  have hvl : ‖v‖^2 ≤ 1-s^2 := by
    rw [hv]
    exact sub_le_sub_right (by nlinarith [norm_nonneg x]) _
  let z := (s+e)/b
  let y := a⁻¹ • v+z • u
  have hyNorm : ‖y‖^2 = (a⁻¹)^2*‖v‖^2+z^2 := by
    rw [show y = a⁻¹ • v+z • u from rfl, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hu, one_pow, mul_one,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u v, ho,
      mul_zero, mul_zero, mul_zero, add_zero]
  have haInv : (a⁻¹)^2 = (n^2-1)/n^2 := by
    dsimp only [a, centralAlpha]
    rw [inv_div, div_pow, Real.sq_sqrt hp.le]
  have hnum : (a⁻¹)^2*(1-s^2)+z^2 =
      1+(2*(n+1)/n^2)*s*(s+1) := by
    rw [haInv]
    dsimp only [z,e,b,centralBeta,centralShift]
    field_simp [hn0.ne', hNp.ne']
    ring
  have hyB : ‖y‖^2 ≤ 1 := by
    rw [hyNorm]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hvl (sq_nonneg a⁻¹)) _).trans
    rw [hnum]
    have hn' : 0 ≤ 2*(n+1)/n^2 := by positivity
    have hneg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn' hs0) (by linarith only [hs1] : 0 ≤ s+1)
    linarith only [hneg]
  refine ⟨y, by nlinarith [norm_nonneg y], ?_⟩
  have hyInner : inner ℝ u y = z := by
    simp only [y, inner_add_right, real_inner_smul_right, ho, hu', mul_zero, mul_one, zero_add]
  rw [axialMap_apply, hyInner]
  change a • (a⁻¹ • (x-s • u)+z • u)+((b-a)*z) • u = x+e • u
  rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hz : b*z = s+e := by dsimp only [z]; field_simp [hb.ne']
  calc
    x - s • u + (a*z) • u + ((b-a)*z) • u = x-s • u+(b*z) • u := by module
    _ = _ := by rw [hz]; module


section Volume

open Matrix
variable [FiniteDimensional ℝ E]

/-- Determinant of the genuine rank-one stretch, by the matrix
determinant lemma in a finite orthonormal basis. -/
theorem axialMap_det (u : E) (hu : ‖u‖ = 1) {a b : ℝ} (ha : a ≠ 0) :
    LinearMap.det (axialMap u a b : E →ₗ[ℝ] E) = a^Module.finrank ℝ E * (b/a) := by
  let D := Module.finrank ℝ E
  let B := stdOrthonormalBasis ℝ E
  let v : Fin D → ℝ := B.repr u
  let c := (b-a)/a
  have hv : v ⬝ᵥ v = 1 := by
    have h := B.repr.norm_map u
    rw [hu] at h
    have hh : ‖B.repr u‖^2 = (1:ℝ) := by rw [h]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hh
    simpa only [v, dotProduct, pow_two] using hh
  have hvc : v ⬝ᵥ (c • v) = c := by rw [dotProduct_smul, hv, smul_eq_mul, mul_one]
  have hM := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) (c • v) v
  rw [← Matrix.vecMulVec_eq Unit, Matrix.smul_vecMulVec, hvc] at hM
  have hmat : LinearMap.toMatrix B.toBasis B.toBasis (axialMap u a b : E →ₗ[ℝ] E) =
      a • (1+c • Matrix.vecMulVec v v) := by
    have he : a*c = b-a := by dsimp only [c]; field_simp
    simp only [axialMap, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, map_add, map_smul, LinearMap.toMatrix_id,
      InnerProductSpace.toMatrix_rankOne, star_trivial, smul_add, smul_smul, he, v]
    rw [show ⇑(B.toBasis.repr u) = (B.repr u).ofLp from funext (B.coe_toBasis_repr_apply u)]
  rw [← LinearMap.det_toMatrix B.toBasis, hmat, Matrix.det_smul, hM, Fintype.card_fin]
  congr 1
  dsimp only [c]
  field_simp
  ring

/-- The log-volume contraction bound for each central cut. -/
theorem central_det_bound (u : E) (hu : ‖u‖ = 1) (hn : 2 ≤ Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let M : E →ₗ[ℝ] E := axialMap u (centralAlpha n) (centralBeta n)
    0 < LinearMap.det M ∧ LinearMap.det M ≤ Real.exp (-(1/(2*(n+1)))) := by
  intro n M
  let a := centralAlpha n
  let b := centralBeta n
  have hn' : 2 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hp : 0 < n^2-1 := by nlinarith only [hn', sq_nonneg (n-2)]
  have hNp : 0 < n+1 := by positivity
  have ha : 0 < a := div_pos hn0 (Real.sqrt_pos.mpr hp)
  have hb : 0 < b := div_pos hn0 hNp
  have hd := axialMap_det u hu ha.ne' (b := b)
  change LinearMap.det M = _ at hd
  have hdetpos : 0 < LinearMap.det M := by rw [hd]; positivity
  refine ⟨hdetpos, (Real.log_le_iff_le_exp hdetpos).mp ?_⟩
  have he (t : ℝ) (ht : 0 < t) : Real.log (t^2) = 2*Real.log t := by
    rw [pow_two, Real.log_mul ht.ne' ht.ne']
    ring
  have ha2 : a^2-1 = (n^2-1)⁻¹ := by
    dsimp only [a, centralAlpha]
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
    ring
  have hla := Real.log_le_sub_one_of_pos (sq_pos_of_pos ha)
  rw [he a ha, ha2] at hla
  have hlb := Real.log_le_sub_one_of_pos hb
  have hb1 : b-1 = -(n+1)⁻¹ := by dsimp only [b, centralBeta]; field_simp; ring
  rw [hb1] at hlb
  have hcomp : (n-1)*(n^2-1)⁻¹ = (n+1)⁻¹ := by
    field_simp [hp.ne', hNp.ne']
    ring
  rw [hd, Real.log_mul (pow_ne_zero _ ha.ne') (div_ne_zero hb.ne' ha.ne'), Real.log_pow,
    Real.log_div hb.ne' ha.ne']
  change n*Real.log a + (Real.log b - Real.log a) ≤ -(1/(2*(n+1)))
  have h := mul_le_mul_of_nonneg_left hla (show 0 ≤ n-1 by linarith)
  rw [hcomp] at h
  rw [show 1/(2*(n+1)) = (n+1)⁻¹/2 by field_simp [hNp.ne']]
  nlinarith only [h, hlb]

end Volume


/-- The exceptional one-dimensional update is interval bisection;
there is no perpendicular direction to stretch. -/
def cutAlpha (n : ℝ) : ℝ := if n = 1 then 1 else centralAlpha n

theorem cut_half_ball [FiniteDimensional ℝ E] (hn : 1 ≤ Module.finrank ℝ E) (u x : E)
    (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1) (hs : inner ℝ u x ≤ 0) :
    let n : ℝ := Module.finrank ℝ E
    ∃ y : E, ‖y‖ ≤ 1 ∧
      axialMap u (cutAlpha n) (centralBeta n) y = x+centralShift n • u := by
  by_cases h1 : Module.finrank ℝ E = 1
  · let B := FiniteDimensional.orthonormalBasisSingleton Unit ℝ h1 u hu
    let t := inner ℝ u x
    have hrepr : t • u = x := by
      simpa only [B, t, Fintype.sum_unique, OrthonormalBasis.repr_apply_apply,
        FiniteDimensional.orthonormalBasisSingleton_apply] using B.sum_repr x
    have hb : -1 ≤ t := by
      have h := abs_real_inner_le_norm u x
      rw [hu, one_mul, abs_le] at h
      exact (neg_le_neg hx).trans h.1
    have htu : t ≤ 0 := hs
    refine ⟨(2*t+1) • u, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_le]
      constructor <;> linarith only [hb, htu]
    · simp only [h1, Nat.cast_one, cutAlpha, ite_eq_left, centralBeta, centralShift]
      have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      rw [axialMap_apply, real_inner_smul_right, hu', mul_one, ← hrepr]
      module
  · have hn₂ : 2 ≤ Module.finrank ℝ E := by omega
    have hn₂' : 2 ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn₂
    have hne : (Module.finrank ℝ E : ℝ) ≠ 1 := by exact_mod_cast h1
    simpa only [cutAlpha, ite_eq_right hne] using central_half_ball hn₂' u x hu hx hs

theorem cut_det_bound [FiniteDimensional ℝ E] (u : E) (hu : ‖u‖ = 1)
    (hn : 1 ≤ Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let M : E →ₗ[ℝ] E := axialMap u (cutAlpha n) (centralBeta n)
    0 < LinearMap.det M ∧ LinearMap.det M ≤ Real.exp (-(1/(2*(n+1)))) := by
  by_cases h1 : Module.finrank ℝ E = 1
  · simp only [h1, Nat.cast_one, cutAlpha, ite_eq_left, centralBeta]
    rw [axialMap_det u hu one_ne_zero, h1]
    norm_num
    linarith only [Real.add_one_le_exp (-(1/4):ℝ)]
  · have hn₂ : 2 ≤ Module.finrank ℝ E := by omega
    have hne : (Module.finrank ℝ E : ℝ) ≠ 1 := by exact_mod_cast h1
    simpa only [cutAlpha, ite_eq_right hne] using central_det_bound u hu hn₂


section Recurrence

open MeasureTheory
open scoped ENNReal
variable [FiniteDimensional ℝ E] [CompleteSpace E]

structure Ellipsoid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  center : E
  factor : E →L[ℝ] E

def Ellipsoid.det (S : Ellipsoid E) : ℝ := LinearMap.det (S.factor : E →ₗ[ℝ] E)

def Ellipsoid.region (S : Ellipsoid E) : Set E :=
  (fun v : E => S.center+S.factor v) '' closedBall 0 1

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem Ellipsoid.mem_region {S : Ellipsoid E} {x : E} :
    x ∈ S.region ↔ ∃ v : E, ‖v‖ ≤ 1 ∧ x = S.center+S.factor v := by
  simp only [Ellipsoid.region, mem_image, mem_closedBall, dist_zero_right, eq_comm]

def Ellipsoid.start (R : ℝ) : Ellipsoid E := ⟨0, R • ContinuousLinearMap.id ℝ E⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem Ellipsoid.start_det (R : ℝ) :
    (Ellipsoid.start (E:=E) R).det = R^Module.finrank ℝ E := by
  simp [Ellipsoid.det, Ellipsoid.start, LinearMap.det_smul]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem Ellipsoid.start_region {R : ℝ} (hR : 0 < R) :
    (Ellipsoid.start (E:=E) R).region = closedBall 0 R := by
  ext x
  rw [Ellipsoid.mem_region, mem_closedBall, dist_zero_right]
  change (∃ v : E, ‖v‖ ≤ 1 ∧ x = 0+R • v) ↔ ‖x‖ ≤ R
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [zero_add, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hv
  · intro hx
    refine ⟨R⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
      exact (div_le_one hR).mpr hx
    · rw [zero_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

def Ellipsoid.direction (S : Ellipsoid E) (g : E) : E :=
  ‖S.factor.adjoint g‖⁻¹ • S.factor.adjoint g

/-- The exact single-gradient update uses a matrix-vector pullback,
normalization, and a rank-one update of the linear factor. -/
def Ellipsoid.step (S : Ellipsoid E) (g : E) : Ellipsoid E :=
  let d : ℝ := Module.finrank ℝ E
  let u := S.direction g
  ⟨S.center - centralShift d • S.factor u,
    S.factor.comp (axialMap u (cutAlpha d) (centralBeta d))⟩

theorem Ellipsoid.pullback_ne_zero {S : Ellipsoid E} {g : E} (hS : S.det ≠ 0) (hg : g ≠ 0) :
    S.factor.adjoint g ≠ 0 := by
  intro hh
  let A : E →ₗ[ℝ] E := S.factor
  have hA : LinearMap.det A ≠ 0 := hS
  obtain ⟨v,hv⟩ := (A.equivOfDetNeZero hA).surjective g
  change S.factor v = g at hv
  have h := S.factor.adjoint_inner_left v g
  rw [hh, hv] at h
  exact hg (by simpa using h.symm)

theorem Ellipsoid.direction_norm {S : Ellipsoid E} {g : E} (hS : S.det ≠ 0) (hg : g ≠ 0) :
    ‖S.direction g‖ = 1 := by
  have h : 0 < ‖S.factor.adjoint g‖ := norm_pos_iff.mpr (S.pullback_ne_zero hS hg)
  rw [Ellipsoid.direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']

/-- The next ellipsoid contains the entire old region on the retained
side of the center hyperplane. -/
theorem Ellipsoid.step_contains {S : Ellipsoid E} {g : E} (hS : S.det ≠ 0) (hg : g ≠ 0)
    (hd : 1 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ S.region)
    (hcut : inner ℝ g (x-S.center) ≤ 0) : x ∈ (S.step g).region := by
  obtain ⟨v,hv,he⟩ := Ellipsoid.mem_region.mp hx
  let u := S.direction g
  let d : ℝ := Module.finrank ℝ E
  have hu : ‖u‖ = 1 := S.direction_norm hS hg
  rw [he, add_sub_cancel_left] at hcut
  have hcut' : inner ℝ u v ≤ 0 := by
    unfold u Ellipsoid.direction
    rw [real_inner_smul_left, S.factor.adjoint_inner_left v g]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hcut
  obtain ⟨w,hw,hrep⟩ := cut_half_ball hd u v hu hv hcut'
  refine Ellipsoid.mem_region.mpr ⟨w,hw,?_⟩
  change x = S.center-centralShift d • S.factor u +
    S.factor (axialMap u (cutAlpha d) (centralBeta d) w)
  rw [hrep, map_add, map_smul, he]
  module

theorem Ellipsoid.step_det {S : Ellipsoid E} {g : E} (hS : 0 < S.det) (hg : g ≠ 0)
    (hd : 1 ≤ Module.finrank ℝ E) :
    0 < (S.step g).det ∧
      (S.step g).det ≤ S.det * Real.exp (-(1/(2*((Module.finrank ℝ E : ℝ)+1)))) := by
  let d : ℝ := Module.finrank ℝ E
  let u := S.direction g
  have hu : ‖u‖ = 1 := S.direction_norm hS.ne' hg
  obtain ⟨hpos,hdec⟩ := cut_det_bound u hu hd
  have hdet :
      (S.step g).det = S.det * LinearMap.det
        (axialMap u (cutAlpha d) (centralBeta d) : E →ₗ[ℝ] E) := by
    simp only [Ellipsoid.det, Ellipsoid.step, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rfl
  rw [hdet]
  exact ⟨mul_pos hS hpos, mul_le_mul_of_nonneg_left hdec hS.le⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
theorem Ellipsoid.volume_region (S : Ellipsoid E) :
    volume S.region = ENNReal.ofReal |S.det| * volume (closedBall (0:E) 1) := by
  have htranslate : (fun x : E => S.center+x) '' (S.factor '' closedBall 0 1) =
      (fun x : E => -S.center+x) ⁻¹' (S.factor '' closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      change -S.center + (S.center + w) ∈ (S.factor '' closedBall (0:E) 1)
      simpa only [neg_add_cancel_left] using hw
    · intro hx
      exact ⟨-S.center+x,hx,by simp⟩
  unfold Ellipsoid.region
  rw [← image_image, htranslate, measure_preimage_add (volume : Measure E),
    Measure.addHaar_image_continuousLinearMap]
  rfl

omit [CompleteSpace E] in
/-- The fixed radius-r ball enforces a lower bound r^d on the
determinant of every ellipsoid which contains it. -/
theorem Ellipsoid.det_lower_of_contains (S : Ellipsoid E) {r : ℝ} (hr : 0 < r) (p : E)
    (hB : closedBall p r ⊆ S.region) (hS : 0 ≤ S.det) : r^Module.finrank ℝ E ≤ S.det := by
  let P : Ellipsoid E := ⟨p, r • ContinuousLinearMap.id ℝ E⟩
  have hP : P.region = closedBall p r := by
    ext x
    rw [Ellipsoid.mem_region, mem_closedBall, dist_eq_norm]
    change (∃ v : E, ‖v‖ ≤ 1 ∧ x = p+r • v) ↔ ‖x-p‖ ≤ r
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hv
    · intro hx
      refine ⟨r⁻¹ • (x-p), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
        exact (div_le_one hr).mpr hx
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hPdet : P.det = r^Module.finrank ℝ E := Ellipsoid.start_det r
  have hm := measure_mono (μ := (volume : Measure E)) hB
  rw [← hP, P.volume_region, S.volume_region, hPdet, abs_of_nonneg (pow_nonneg hr.le _),
    abs_of_nonneg hS] at hm
  have hball : 0 < volume (closedBall (0:E) 1) := measure_closedBall_pos _ _ one_pos
  have hfin : volume (closedBall (0:E) 1) < ∞ := measure_closedBall_lt_top
  have hh := (ENNReal.mul_le_mul_iff_right hball.ne' hfin.ne).mp (by simpa only [mul_comm] using hm)
  exact (ENNReal.ofReal_le_ofReal_iff hS).mp hh

/-- Sequence of central cuts driven solely by one gradient at each
center. Only the prefix preceding the first accepted gradient is
used by the stopping routine. -/
def ellipsoidIter (oracle : E → E) (R : ℝ) : ℕ → Ellipsoid E
  | 0 => Ellipsoid.start R
  | k+1 => let S := ellipsoidIter oracle R k; S.step (oracle S.center)

/-- The every-execution stopping certificate. After N rejected cuts
the deterministic determinant is too small to contain the fixed
ball. Thus a check among the first N+1 oracle calls must accept. -/
theorem ellipsoid_stops {F : E → ℝ} {m L η R : ℝ}
    (hF : StrongConvexOn univ m F) (hD : Differentiable ℝ F)
    (hm : 0 < m) (hL : 0 < L) (hη : 0 < η) (hR : 0 < R)
    (hLip : ∀ y z, ‖gradient F y-gradient F z‖ ≤ L*‖y-z‖)
    (hd : 1 ≤ Module.finrank ℝ E) (p : E) (hmode : ∀ x, F p ≤ F x)
    (hB : closedBall p (m*η/L^2) ⊆ closedBall 0 R) (N : ℕ)
    (hN : R^Module.finrank ℝ E * Real.exp (-(N:ℝ)/(2*((Module.finrank ℝ E:ℝ)+1))) <
      (m*η/L^2)^Module.finrank ℝ E) :
    ∃ k ≤ N, let y := (ellipsoidIter (gradient F) R k).center
      ‖gradient F y‖ ≤ η ∧ ‖y-p‖ ≤ η/m := by
  by_contra! hbad
  let d : ℝ := Module.finrank ℝ E
  let s : ℝ := 1/(2*(d+1))
  let r : ℝ := m*η/L^2
  have hr : 0 < r := by dsimp only [r]; positivity
  let S := ellipsoidIter (gradient F) R
  have hgood (k : ℕ) (hk : k ≤ N) :
      0 < (S k).det ∧ closedBall p r ⊆ (S k).region ∧
      (S k).det ≤ R^Module.finrank ℝ E * Real.exp (-(k:ℝ)*s) := by
    induction k with
    | zero =>
      change 0 < (Ellipsoid.start (E:=E) R).det ∧
        closedBall p r ⊆ (Ellipsoid.start (E:=E) R).region ∧ _
      rw [Ellipsoid.start_det, Ellipsoid.start_region hR]
      exact ⟨pow_pos hR _, hB, by simp [S, ellipsoidIter, Ellipsoid.start_det]⟩
    | succ k ih =>
      obtain ⟨hkPos,hkBall,hkDet⟩ := ih (Nat.le_of_succ_le hk)
      have hk' := hbad k (Nat.le_of_succ_le hk)
      have hc : η < ‖gradient F (S k).center‖ := by
        by_contra! hh
        have hdist := gradient_distance hF hD hm p (S k).center hmode
        exact hk' ⟨hh, hdist.trans (div_le_div_of_nonneg_right hh hm.le)⟩
      have hg : gradient F (S k).center ≠ 0 := norm_pos_iff.mp (hη.trans hc)
      obtain ⟨hpos,hdec⟩ := Ellipsoid.step_det hkPos hg hd
      refine ⟨hpos, ?_, ?_⟩
      · intro x hx
        exact Ellipsoid.step_contains hkPos.ne' hg hd (hkBall hx)
          (gradient_center_cut hF hD hm hL hLip p (S k).center hmode hc.le x
            ((mem_closedBall.mp hx).trans_eq' (dist_eq_norm x p)))
      · have hdec' : (S (k+1)).det ≤ (S k).det * Real.exp (-s) := by
          simpa only [s, d, S, ellipsoidIter] using hdec
        refine hdec'.trans ((mul_le_mul_of_nonneg_right hkDet (Real.exp_nonneg _)).trans_eq ?_)
        rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
        congr 2
        ring
  have hf := hgood N le_rfl
  have hlower := Ellipsoid.det_lower_of_contains (S N) hr p hf.2.1 hf.1.le
  have hh := hlower.trans hf.2.2
  rw [show -(N:ℝ)*s = -(N:ℝ)/(2*(d+1)) by simp only [s, div_eq_mul_inv, one_mul]] at hh
  exact (not_lt_of_ge hh) hN


/-- The logarithm appears only in the proved budget, never in the
gradient-driven program. -/
theorem log_cut_budget (d N : ℕ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hN : 2*(d+1)*(d:ℝ)*Real.log (R/r) < N) :
    R^d * Real.exp (-(N:ℝ)/(2*(d+1))) < r^d := by
  let c : ℝ := 2*(d+1)
  have hc : 0 < c := by unfold c; positivity
  have hcoef : (d:ℝ)*Real.log (R/r) < (N:ℝ)/c := by
    apply (lt_div_iff₀ hc).mpr
    convert hN using 1
    · dsimp only [c]; ring
  rw [Real.log_div hR.ne' hr.ne'] at hcoef
  calc
    _ = Real.exp ((d:ℝ)*Real.log R - (N:ℝ)/c) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hR]
      congr 2
      simp only [neg_div, c]
    _ < Real.exp ((d:ℝ)*Real.log r) := Real.exp_lt_exp.mpr (by linarith only [hcoef])
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hr]

open ConvexAnalysis

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The objective is unit strongly convex even for merely convex V. -/
theorem unit_objective_strong {V : E → ℝ} (hV : ConvexOn ℝ univ V) (x : E) :
    StrongConvexOn univ 1 (fun y => MoreauCurvature.objective V x y) := by
  apply strongConvexOn_iff_convex.mpr
  let A : E →ₗ[ℝ] ℝ := -(innerSL ℝ x).toLinearMap
  have hA := (A.convexOn convex_univ).add_const (‖x‖^2/2)
  have he : (fun y => MoreauCurvature.objective V x y - 1/2*‖y‖^2) =
      fun y => V y+(A y+‖x‖^2/2) := by
    funext y
    simp only [MoreauCurvature.objective, A, LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, norm_sub_sq_real, real_inner_comm x y]
    ring
  rw [he]
  exact hV.add hA

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_objective_derivative {V : E → ℝ} (hV : Differentiable ℝ V) (x y : E) :
    HasFDerivAt (fun z => MoreauCurvature.objective V x z)
      (fderiv ℝ V y + innerSL ℝ (y-x)) y := by
  convert (hV y).hasFDerivAt.add
    (((hasFDerivAt_id y).sub_const x).norm_sq.const_mul (1/2)) using 1
  · funext z; simp only [MoreauCurvature.objective, div_eq_mul_inv, one_mul, mul_comm, Pi.add_apply, id_eq]
  · ext u
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq]
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cut oracle is one call to the prior gradient plus a vector
subtraction and addition; the objective is never evaluated. -/
theorem unit_objective_gradient {V : E → ℝ} (hV : Differentiable ℝ V) (x y : E) :
    gradient (fun z => MoreauCurvature.objective V x z) y = gradient V y + (y-x) := by
  apply (toDual ℝ E).injective
  rw [map_add, toDual_gradient, toDual_gradient, (unit_objective_derivative hV x y).fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual proximal point is within the norm of the input, since
the rounded regularized potential has its minimum at the origin. -/
theorem unit_prox_norm_le {V : E → ℝ} (hV : ConvexOn ℝ univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ y, V 0 ≤ V y) (x : E) :
    ‖prox (fun z => (V z : EReal)) x‖ ≤ ‖x‖ := by
  let p := prox (fun z => (V z : EReal)) x
  let F := fun z => MoreauCurvature.objective V x z
  have hp : ∀ y, F p ≤ F y := MoreauFallback.unit_prox_minimizes V hV hD.continuous x
  have hg := gradient_at_mode_zero p hp
  change gradient (fun z => MoreauCurvature.objective V x z) p = 0 at hg
  rw [unit_objective_gradient hD x p] at hg
  have he : gradient V p = x-p := by
    calc
      _ = (gradient V p+(p-x))+(x-p) := by module
      _ = _ := by rw [hg, zero_add]
  have hh := strong_gradient_monotone (strongConvexOn_zero.mpr hV) hD 0 p
  rw [gradient_at_mode_zero 0 h0, sub_zero, sub_zero, zero_mul, he,
    inner_sub_left, real_inner_self_eq_norm_sq] at hh
  have hl := real_inner_le_norm x p
  change ‖p‖ ≤ ‖x‖
  by_cases h : p = 0
  · simp [h]
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr h
  apply le_of_mul_le_mul_right _ hp0
  nlinarith only [hh, hl]

/-- The checked every-run bound for the actual normalized proximal
problem. The oracle in the recurrence performs one call to grad V.
If eta = u^(-C)(1+‖x‖), the displayed budget is O(d² log(u L)). -/
theorem v13_approx_prox_stop {V : E → ℝ} (hV : ConvexOn ℝ univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ y, V 0 ≤ V y)
    {L L₀ : ℝ} (hL : 1 ≤ L) (hLL : L₀+1 ≤ L)
    (hLip : ∀ y z, ‖gradient V y-gradient V z‖ ≤ L₀*‖y-z‖)
    (hd : 1 ≤ Module.finrank ℝ E) (x : E) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1+‖x‖) (N : ℕ)
    (hN : 2*((Module.finrank ℝ E:ℝ)+1)*(Module.finrank ℝ E:ℝ)*
      Real.log ((2*(1+‖x‖))/(η/L^2)) < N) :
    let p := prox (fun z => (V z : EReal)) x
    let oracle := fun y => gradient V y + (y-x)
    ∃ k ≤ N, let y := (ellipsoidIter oracle (2*(1+‖x‖)) k).center
      ‖oracle y‖ ≤ η ∧ ‖(x-y)-(x-p)‖ ≤ η := by
  intro p oracle
  let R := 2*(1+‖x‖)
  let F := fun y => MoreauCurvature.objective V x y
  have hFs : StrongConvexOn univ 1 F := unit_objective_strong hV x
  have hFD : Differentiable ℝ F := fun y => (unit_objective_derivative hD x y).differentiableAt
  have hEq : gradient F = oracle := funext (unit_objective_gradient hD x)
  have hFL (y z : E) : ‖gradient F y-gradient F z‖ ≤ L*‖y-z‖ := by
    rw [hEq]
    change ‖(gradient V y+(y-x))-(gradient V z+(z-x))‖ ≤ _
    rw [show (gradient V y+(y-x))-(gradient V z+(z-x)) =
      (gradient V y-gradient V z)+(y-z) by module]
    exact (norm_add_le _ _).trans (by
      have h := hLip y z
      have h' := mul_le_mul_of_nonneg_right hLL (norm_nonneg (y-z))
      nlinarith only [h, h'])
  have hp : ∀ y, F p ≤ F y := MoreauFallback.unit_prox_minimizes V hV hD.continuous x
  have hpn : ‖p‖ ≤ ‖x‖ := unit_prox_norm_le hV hD h0 x
  have hL0 := zero_lt_one.trans_le hL
  have rpos : 0 < η/L^2 := by positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hB : closedBall p (1*η/L^2) ⊆ closedBall 0 R := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm, sub_zero]
    have hy' : ‖y-p‖ ≤ η/L^2 := by simpa only [mem_closedBall, dist_eq_norm, one_mul] using hy
    have hLL' : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-1)]
    have hrle : η/L^2 ≤ 1+‖x‖ := by
      apply (div_le_iff₀ (sq_pos_of_pos hL0)).mpr
      nlinarith only [hη', mul_le_mul_of_nonneg_left hLL' (show 0 ≤ 1+‖x‖ by positivity)]
    have hn : ‖y‖ ≤ ‖y-p‖+‖p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-p) p
    dsimp only [R]
    linarith only [hy', hrle, hpn, hn, norm_nonneg x]
  have hbudget := log_cut_budget (Module.finrank ℝ E) N hR rpos hN
  have hstop := ellipsoid_stops hFs hFD one_pos hL0 hη hR hFL hd p hp hB N
    (by simpa only [one_mul] using hbudget)
  rw [hEq] at hstop
  obtain ⟨k,hk,hy,hy'⟩ := hstop
  refine ⟨k,hk,hy,?_⟩
  simpa only [show ∀ y : E, (x-y)-(x-p) = p-y from fun y => by module,
    norm_sub_rev p, div_one] using hy'


/-- Fuelled operational search. The first component counts oracle
calls; in each branch a single oracle value is computed and used for
both the residual test and the update. -/
def Ellipsoid.search (oracle : E → E) (η : ℝ) : ℕ → Ellipsoid E → ℕ × Option E
  | 0, S =>
    let g := oracle S.center
    (1, if ‖g‖ ≤ η then some S.center else none)
  | k+1, S =>
    let g := oracle S.center
    if ‖g‖ ≤ η then (1, some S.center)
    else let t := Ellipsoid.search oracle η k (S.step g); (t.1+1,t.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ellipsoid.search_le (g : E → E) (η : ℝ) (N : ℕ) (S : Ellipsoid E) :
    (Ellipsoid.search g η N S).1 ≤ N+1 := by
  induction N generalizing S with
  | zero => simp [search]
  | succ k ih =>
    by_cases h : ‖g S.center‖ ≤ η
    · simp [search, h]
    · have hh := ih (S.step (g S.center))
      simp only [search, ite_eq_right h]
      omega

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ellipsoid.search_sound (g : E → E) (η : ℝ) (N : ℕ) (S : Ellipsoid E) {y : E}
    (h : (Ellipsoid.search g η N S).2 = some y) : ‖g y‖ ≤ η := by
  induction N generalizing S with
  | zero =>
    by_cases hh : ‖g S.center‖ ≤ η
    · have he : S.center = y := by simpa [search, hh] using h
      exact he ▸ hh
    · simp [search, hh] at h
  | succ k ih =>
    by_cases hh : ‖g S.center‖ ≤ η
    · have he : S.center = y := by simpa [search, hh] using h
      exact he ▸ hh
    · exact ih _ (by simpa [search, hh] using h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Ellipsoid.search_complete (g : E → E) (η : ℝ) (N : ℕ) (S : Ellipsoid E)
    (j : ℕ) (hj : j ≤ N)
    (h : ‖g (((fun T : Ellipsoid E => T.step (g T.center))^[j]) S).center‖ ≤ η) :
    ∃ y, (Ellipsoid.search g η N S).2 = some y := by
  induction N generalizing S j with
  | zero =>
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact ⟨S.center, by simp [search, show ‖g S.center‖ ≤ η from h]⟩
  | succ k ih =>
    by_cases hh : ‖g S.center‖ ≤ η
    · exact ⟨S.center, by simp [search, hh]⟩
    · cases j with
      | zero => exact False.elim (hh h)
      | succ j =>
        rw [Function.iterate_succ_apply] at h
        obtain ⟨y,hy⟩ := ih (S.step (g S.center)) j (Nat.le_of_succ_le_succ hj) h
        exact ⟨y, by simpa [search, hh] using hy⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ellipsoidIter_eq_iterate (g : E → E) (R : ℝ) (j : ℕ) :
    ellipsoidIter g R j =
      ((fun T : Ellipsoid E => T.step (g T.center))^[j]) (Ellipsoid.start R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [ellipsoidIter, ih]

/-- Prove a safe exact-arithmetic cut budget from successive doubling,
without evaluating a logarithm in the implementation. -/
theorem binary_cut_budget {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (d j : ℕ) (hd : 1 ≤ d)
    (hj : R/r ≤ (2:ℝ)^j) :
    2*((d:ℝ)+1)*(d:ℝ)*Real.log (R/r) < (2*(d+1)*d*(j+1) : ℕ) := by
  have h := (Real.log_le_log_iff (div_pos hR hr) (pow_pos (by norm_num) _)).mpr hj
  rw [Real.log_pow] at h
  have hl : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at hh
    exact hh
  have h₁ := h.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (j:ℝ) by positivity))
  have hD : 0 < (d:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  push_cast
  exact mul_lt_mul_of_pos_left (by linarith only [h₁]) (by positivity)

theorem binary_radius_exists (R r : ℝ) :
    ∃ j : ℕ, R/r ≤ (2:ℝ)^j := by
  have h : Filter.Tendsto (fun n : ℕ => (2:ℝ)^n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact ((Filter.tendsto_atTop.1 h) (R/r)).exists

/-- Every execution of the fuelled exact-gradient search returns a
proximal gradient estimate, with the explicit arithmetic-only budget
obtained by doubling the radius ratio. -/
theorem v13_approx_prox_search {V : E → ℝ} (hV : ConvexOn ℝ univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ y, V 0 ≤ V y)
    {L L₀ : ℝ} (hL : 1 ≤ L) (hLL : L₀+1 ≤ L)
    (hLip : ∀ y z, ‖gradient V y-gradient V z‖ ≤ L₀*‖y-z‖)
    (hd : 1 ≤ Module.finrank ℝ E) (x : E) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1+‖x‖) (j : ℕ)
    (hj : (2*(1+‖x‖))/(η/L^2) ≤ (2:ℝ)^j) :
    let d := Module.finrank ℝ E
    let N := 2*(d+1)*d*(j+1)
    let p := prox (fun z => (V z : EReal)) x
    let oracle := fun y => gradient V y + (y-x)
    let output := Ellipsoid.search oracle η N (Ellipsoid.start (2*(1+‖x‖)))
    output.1 ≤ N+1 ∧
      ∃ y, output.2 = some y ∧ ‖(x-y)-(x-p)‖ ≤ η := by
  intro d N p oracle output
  let R : ℝ := 2*(1+‖x‖)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL0 := zero_lt_one.trans_le hL
  have hr : 0 < η/L^2 := by positivity
  have h := binary_cut_budget hR hr d j hd hj
  obtain ⟨k,hk,hg,_⟩ := v13_approx_prox_stop hV hD h0 hL hLL hLip hd x hη hη' N h
  rw [ellipsoidIter_eq_iterate] at hg
  obtain ⟨y,hy⟩ := Ellipsoid.search_complete oracle η N (Ellipsoid.start R) k hk hg
  refine ⟨Ellipsoid.search_le oracle η N (Ellipsoid.start R), y, hy, ?_⟩
  have hs := Ellipsoid.search_sound oracle η N (Ellipsoid.start R) hy
  let F := fun z => MoreauCurvature.objective V x z
  have hp : ∀ z, F p ≤ F z := MoreauFallback.unit_prox_minimizes V hV hD.continuous x
  have hG : ‖gradient F y‖ ≤ η := by simpa only [F, unit_objective_gradient hD x, oracle] using hs
  have hdist := gradient_distance (unit_objective_strong hV x)
    (fun z => (unit_objective_derivative hD x z).differentiableAt) one_pos p y hp
  rw [show (x-y)-(x-p) = p-y by module, norm_sub_rev p]
  simpa only [div_one] using hdist.trans (by simpa only [div_one] using hG)

end Recurrence

end
end ColdStartV13.ProxEllipsoid
