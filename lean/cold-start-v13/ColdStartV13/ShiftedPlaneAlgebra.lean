import ColdStartV13.ScoreAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Deterministic Gibbs supporting-plane calculation
The score convention is log numerator/reference = grad V - grad U.
The signed cost before optimizing the transport displacement keeps the exact
1/(2v) coefficient. The finite-conjugate domain is explicit. -/
namespace ColdStartV13.ShiftedPlaneAlgebra
open MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.ScoreAlgebra

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def conjugate (V : E → ℝ) (g : E) : ℝ :=
  sSup (range (fun x => inner ℝ g x - V x))

def finiteConjugate (V : E → ℝ) (g : E) : Prop :=
  BddAbove (range (fun x => inner ℝ g x - V x))

theorem conjugate_support {V : E → ℝ} {g : E}
    (hg : finiteConjugate V g) (y : E) :
    inner ℝ g y - conjugate V g ≤ V y := by
  have h := le_csSup hg ⟨y,rfl⟩
  change inner ℝ g y - V y ≤ conjugate V g at h
  linarith only [h]

theorem quadratic_displacement_bound {v : ℝ} (hv : 0 < v) (u e : E) :
    -(v/2) * ‖u‖^2 ≤ inner ℝ u e + ‖e‖^2 / (2*v) := by
  have h := sq_nonneg ‖e+v • u‖
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hv,
    mul_pow,real_inner_smul_right,real_inner_comm u e] at h
  apply (mul_le_mul_iff_left₀ (show 0 < 2*v by positivity)).mp
  calc
    (-(v/2)*‖u‖^2) * (2*v) = -(v^2 * ‖u‖^2) := by ring
    _ ≤ (inner ℝ u e + ‖e‖^2/(2*v))*(2*v) := by
      have he : ‖e‖^2/(2*v)*(2*v)=‖e‖^2 := div_mul_cancel₀ _ (by positivity)
      rw [add_mul,he]
      nlinarith only [h]

theorem norm_add_sq_le_two (a b : E) :
    ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  rw [norm_add_sq_real]
  have h := sq_nonneg ‖a-b‖
  rw [norm_sub_sq_real] at h
  linarith only [h]

theorem shifted_plane_pointwise {V : E → ℝ} {g q u x y w : E} {ξ v : ℝ}
    (hξ : 0 < ξ) (hv : 0 < v) (hwindow : 2*ξ*v ≤ 1)
    (hg : finiteConjugate V g) :
    V x + inner ℝ g w - forceGap V x q g ξ - v*‖q-u‖^2 ≤
      V y - inner ℝ u (y-w-x) + ‖y-w-x‖^2/(2*v) := by
  let e := y-w-x
  have hy : y = w+x+e := by dsimp [e]; abel
  have hsup := conjugate_support hg y
  rw [hy,inner_add_right,inner_add_right] at hsup
  rw [← hy] at hsup
  have hdisp := quadratic_displacement_bound hv (g-u) e
  rw [inner_sub_left] at hdisp
  have hsum := norm_add_sq_le_two (g-q) (q-u)
  rw [show g-q+(q-u)=g-u by abel] at hsum
  have hv' : v ≤ 1/(2*ξ) := by
    apply (le_div_iff₀ (show 0 < 2*ξ by positivity)).2
    nlinarith only [hwindow]
  have hcost : (v/2)*‖g-u‖^2 ≤ ‖g-q‖^2/(2*ξ) + v*‖q-u‖^2 := by
    calc
      (v/2)*‖g-u‖^2 ≤ (v/2)*(2*(‖g-q‖^2+‖q-u‖^2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = v*‖g-q‖^2+v*‖q-u‖^2 := by ring
      _ ≤ ‖g-q‖^2/(2*ξ)+v*‖q-u‖^2 := by
        have h := mul_le_mul_of_nonneg_right hv' (sq_nonneg ‖g-q‖)
        rw [one_div] at h
        rw [div_eq_mul_inv]
        linarith only [h, mul_comm ((2*ξ)⁻¹) (‖g-q‖^2)]
  change V x + inner ℝ g w - forceGap V x q g ξ - v*‖q-u‖^2 ≤
    V y - inner ℝ u e+‖e‖^2/(2*v)
  unfold forceGap conjugate at *
  linarith only [hsup,hdisp,hcost]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The analytic entropy subgradient estimate is a separate input. This
theorem only integrates the optimized deterministic comparison. -/
theorem integrate_shifted_plane {μ : Measure Ω} {V : E → ℝ}
    {X Y G q u : Ω → E} {f : Ω → ℝ} {w : E} {ξ v L : ℝ}
    (hξ : 0 < ξ) (hv : 0 < v) (hwindow : 2*ξ*v ≤ 1)
    (hdom : ∀ᵐ ω ∂μ, finiteConjugate V (G ω))
    (hi : Integrable (fun ω => f ω + V (X ω)+inner ℝ (G ω) w -
      forceGap V (X ω) (q ω) (G ω) ξ - v*‖q ω-u ω‖^2) μ)
    (hj : Integrable (fun ω => f ω + V (Y ω) -
      inner ℝ (u ω) (Y ω-w-X ω) + ‖Y ω-w-X ω‖^2/(2*v)) μ)
    (hEntropy : (∫ ω, f ω + V (Y ω) -
      inner ℝ (u ω) (Y ω-w-X ω) + ‖Y ω-w-X ω‖^2/(2*v) ∂μ) ≤ L) :
    (∫ ω, f ω + V (X ω)+inner ℝ (G ω) w -
      forceGap V (X ω) (q ω) (G ω) ξ - v*‖q ω-u ω‖^2 ∂μ) ≤ L := by
  refine (integral_mono_ae hi hj ?_).trans hEntropy
  filter_upwards [hdom] with ω hω
  have h := shifted_plane_pointwise (V:=V) (q:=q ω) (u:=u ω)
    (x:=X ω) (y:=Y ω) (w:=w) hξ hv hwindow hω
  linarith only [h]

end
end ColdStartV13.ShiftedPlaneAlgebra
