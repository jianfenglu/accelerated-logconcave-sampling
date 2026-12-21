import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral algebra for the v13 force covariance comparison

V13 §3, Eq. (hessian). The nontrivial pointwise operator inequality for
the Brascamp–Lieb integrand follows by unitary diagonalization. The
posterior expectation and analytic BL estimate are fed in direction
by direction, so no matrix integrability or formal Hessian of a
nonsmooth prior is assumed implicitly.
-/

namespace ColdStartV13.PosteriorForceCovariance

open Matrix Unitary MeasureTheory
open scoped MatrixOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem psd_conj (u : unitary (Matrix n n ℝ)) {A : Matrix n n ℝ}
    (h : A.PosSemidef) : (conjStarAlgAut ℝ _ u A).PosSemidef := by
  simpa only [conjStarAlgAut_apply, coe_star, star_eq_conjTranspose] using
    h.mul_mul_conjTranspose_same (u : Matrix n n ℝ)

/-- Sharp scalar endpoint bound, including singular B. -/
theorem scalar {k a b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hba : b ≤ a) :
    b^2/(k+b) ≤ a/(k+a)*b := by
  have ha := hb.trans hba
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hb (mul_nonneg hk.le (sub_nonneg.mpr hba))]

/-- Exact resolvent comparison in Löwner order, without assuming any
external eigenvector basis or nonnegative-product rule. -/
theorem resolvent_bound {B : Matrix n n ℝ} {k a : ℝ} (hk : 0 < k)
    (hB : B.PosSemidef) (ha : ((a • (1 : Matrix n n ℝ)) - B).PosSemidef) :
    ((a/(k+a)) • B - B^2 * (k • (1 : Matrix n n ℝ) + B)⁻¹).PosSemidef := by
  let l := hB.1.eigenvalues
  let u := hB.1.eigenvectorUnitary
  let T := conjStarAlgAut ℝ (Matrix n n ℝ) u
  let D : Matrix n n ℝ := diagonal l
  have hdiag : B = T D := by
    simpa only [T, D, u, l, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hB.1.spectral_theorem
  have hb_diag : conjStarAlgAut ℝ (Matrix n n ℝ) (star u) B = D := by
    simpa only [D, u, l, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hB.1.conjStarAlgAut_star_eigenvectorUnitary
  have ha_diag := psd_conj (star u) ha
  rw [map_sub, map_smul, map_one, hb_diag] at ha_diag
  have hl0 (i : n) : 0 ≤ l i := hB.eigenvalues_nonneg i
  have hl1 (i : n) : l i ≤ a := by
    have h := ha_diag.diag_nonneg (i:=i)
    simpa only [D, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      diagonal_apply_eq, sub_nonneg] using h
  let q := fun i => k + l i
  let J : Matrix n n ℝ := diagonal (fun i => (q i)⁻¹)
  have heq : k • (1 : Matrix n n ℝ) + B = T (diagonal q) := by
    have he : diagonal q = k • (1 : Matrix n n ℝ) + D := by
      simp only [D, q, ← diagonal_one, ← diagonal_smul, diagonal_add, Pi.smul_apply,
        smul_eq_mul, mul_one]
    rw [he, map_add, map_smul, map_one, ← hdiag]
  have hq (i : n) : 0 < q i := add_pos_of_pos_of_nonneg hk (hl0 i)
  have hinv : (k • (1 : Matrix n n ℝ) + B)⁻¹ = T J := by
    apply Matrix.inv_eq_right_inv
    rw [heq, ← map_mul, ← map_one T]
    unfold J
    have he : (fun i => q i * (q i)⁻¹) = fun _ => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (hq i).ne'
    rw [diagonal_mul_diagonal, he, diagonal_one]
  have hpoint : ((a/(k+a)) • D - D^2 * J).PosSemidef := by
    unfold D J
    rw [← diagonal_smul, pow_two, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ a/(k+a)*l i - (l i*l i)*(k+l i)⁻¹
    simpa only [sub_nonneg, ← div_eq_mul_inv, ← pow_two] using scalar hk (hl0 i) (hl1 i)
  have h := psd_conj u hpoint
  change (T ((a/(k+a)) • D - D^2 * J)).PosSemidef at h
  rw [map_sub, map_smul, map_mul, map_pow, ← hdiag, ← hinv] at h
  exact h

/-- Real quadratic form used to integrate matrix inequalities without
introducing a choice of matrix norm. -/
def quad (A : Matrix n n ℝ) (v : n → ℝ) : ℝ := dotProduct v (A *ᵥ v)

omit [DecidableEq n] in
theorem quad_sub (A B : Matrix n n ℝ) (v : n → ℝ) :
    quad (A-B) v = quad A v - quad B v := by
  simp [quad, sub_mulVec, dotProduct_sub]

omit [DecidableEq n] in
theorem quad_smul (c : ℝ) (A : Matrix n n ℝ) (v : n → ℝ) :
    quad (c • A) v = c * quad A v := by
  simp [quad, smul_mulVec, dotProduct_smul]

omit [DecidableEq n] in
theorem quad_le {A B : Matrix n n ℝ} (h : (B - A).PosSemidef) (v : n → ℝ) :
    quad A v ≤ quad B v := by
  have hv := h.dotProduct_mulVec_nonneg v
  change 0 ≤ quad (B - A) v at hv
  rwa [quad_sub, sub_nonneg] at hv

/-- Integrate the spectral bound and combine it with directional
Brascamp–Lieb and the true Gaussian expected-Hessian identity.
These last two analytic inputs are intentionally explicit. -/
theorem covariance_le_hessian {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω)
    {B : Ω → Matrix n n ℝ} {C H : Matrix n n ℝ} {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (hC : C.IsHermitian) (hH : H.IsHermitian)
    (hB : ∀ᵐ x ∂p, (B x).PosSemidef ∧ ((a • (1 : Matrix n n ℝ)) - B x).PosSemidef)
    (hBi : ∀ v, Integrable (fun x => quad (B x) v) p)
    (hRi : ∀ v, Integrable
      (fun x => quad ((B x)^2 * ((r^2)⁻¹ • (1 : Matrix n n ℝ) + B x)⁻¹) v) p)
    (hBL : ∀ v, quad C v ≤ ∫ x, quad ((B x)^2 * ((r^2)⁻¹ • (1 : Matrix n n ℝ) + B x)⁻¹) v ∂p)
    (hpost : ∀ v, quad H v = (∫ x, quad (B x) v ∂p) - quad C v) :
    ((a*r^2) • H - C).PosSemidef := by
  let k := (r^2)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have hka : 0 < k+a := add_pos_of_pos_of_nonneg hk ha
  apply PosSemidef.of_dotProduct_mulVec_nonneg ((hH.smul (k:=a*r^2) (by simp [IsSelfAdjoint])).sub hC)
  intro v
  change 0 ≤ quad ((a*r^2) • H - C) v
  rw [quad_sub, quad_smul, hpost]
  have hdom : ∀ᵐ x ∂p,
      quad ((B x)^2 * (k • (1 : Matrix n n ℝ) + B x)⁻¹) v ≤ a/(k+a) * quad (B x) v := by
    filter_upwards [hB] with x hx
    simpa only [quad_smul] using quad_le (resolvent_bound hk hx.1 hx.2) v
  have he := (hBL v).trans (integral_mono_ae (hRi v) ((hBi v).const_mul (a/(k+a))) hdom)
  rw [integral_const_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hka] at he
  have ht : k*r^2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hr).ne'
  have ht' : k * (a*r^2) = a := by rw [mul_left_comm, ht, mul_one]
  by_contra! hbad
  have hf := mul_lt_mul_of_pos_left hbad hk
  rw [mul_sub, ← mul_assoc, ht', mul_zero] at hf
  nlinarith only [he, hf]

end
end ColdStartV13.PosteriorForceCovariance
