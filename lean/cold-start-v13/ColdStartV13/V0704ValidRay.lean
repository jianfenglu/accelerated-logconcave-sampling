import ColdStartV13.VisitGaussianOffTreeSolve

/-! Reuse the local-price checkpoint's deterministic schedule proof with its
own minimal imports. The exact path telescope needs validity of one row,
not the separate multivariate zero-gain local-price analysis. -/
namespace ColdStartV13.V0704FittedDecoderPath
open ClockScheduledHstarPrice VisitGrid VisitController ComparisonTableTree
open Quadrature QuadratureError VisitGaussianOffTreeSolve GaussianSobolev ImplicitRowMap
open ComparisonTableTree.Frame
noncomputable section
variable {d : ℕ}

theorem valid_path (C : Data d) (i : Clock C.p) (path : List (Clock C.p))
    (hh : 2*path.length+2≤C.k) :
    Valid C (radius C.q i path) (C.q^2) (1/2) := by
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hq,hq₂,_,_,_,_⟩ :=
    ColdStartV13.ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq₁ : C.q≤1 := hq₂.trans (by norm_num)
  have hrr : 1/2≤rootRadius C.p i := by
    have hn := node_mem_unitInterval ((2^C.p)^2) i
    unfold rootRadius
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hn.1 (sub_nonneg.mpr hn.2)]
  have hqQ : C.q^2≤1/2 := (pow_le_pow_left₀ hq.le hq₂ 2).trans (by norm_num)
  have hqR : C.q^2≤rootRadius C.p i := hqQ.trans hrr
  have hRad : C.q^C.k≤radius C.q i path := by
    calc
      C.q^C.k≤C.q^(2*path.length+2) := pow_le_pow_of_le_one hq.le hq₁ hh
      _=C.q^2*(C.q^2)^path.length := by rw [pow_add,pow_mul,mul_comm]
      _≤_ := mul_le_mul_of_nonneg_right hqR (by positivity)
  have hR := radius_bounds C.frame.q_pos C.frame.q_ceil i path
  have hS : 1≤(C.q^16)⁻¹ := by
    have hq' : 0<C.q := hq
    have hq16 : C.q^16≤1 := pow_le_one₀ (n:=16) hq'.le hq₁
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le (pow_pos hq' 16) hq16
  exact ⟨hRad,hR.2,le_rfl,
    (mul_le_mul_of_nonneg_right hR.2 (by norm_num)).trans (by linarith), le_rfl,C.frame.q_ceil⟩

local notation "E" => V (Fin d)

theorem fitted_eq (C : Data d) {r : ℝ} (h : Valid C r (C.q^2) (1/2)) (x : E) (z : E×E) :
    fit C h x z = C.frame.localSolve r (radius_pos C h) h.radius_hi x z.1 z.2 := by
  let A := localMatrix C.p C.q C.L r
  let f := nodeForce C r (C.q^2)
  let v := fit C h x z
  let R₀ := rhs C r (C.q^2) x z
  have hv : residual A f v = R₀ :=
    residual_solve A f (force_lip C h) (budget C h).1 (contracts C h) R₀
  have LP := C.frame.local_force_lip (radius_pos C h) h.radius_hi
  have HC := C.frame.local_row r (radius_pos C h) h.radius_hi
  change v = solve A f LP HC C.frame.local_contract R₀
  exact (solve_residual A f LP HC C.frame.local_contract v).symm.trans
    (congrArg (solve A f LP HC C.frame.local_contract) hv)


end
end ColdStartV13.V0704FittedDecoderPath
#print axioms ColdStartV13.V0704FittedDecoderPath.valid_path
#print axioms ColdStartV13.V0704FittedDecoderPath.fitted_eq
