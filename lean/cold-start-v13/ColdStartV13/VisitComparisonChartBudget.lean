import ColdStartV13.ClockJacobi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-! A quantitative chart bound for an array displacement followed by a
linear shear. The determinant correction only uses first and second
derivatives of the observation displacement; no source-potential jet is
used. The manuscript's generated displacement estimates are explicit
inputs here, rather than consequences silently inferred from smoothness. -/
namespace ColdStartV13.VisitComparisonChartBudget
open Filter Set InnerProductSpace ColdStartV13.ClockJacobi
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] in
/-- A genuine Neumann inverse, with a norm bound from its inverse equation. -/
theorem small_operator_inverse {B : E→L[ℝ] E} {k : ℝ}
    (hk : k < 1) (hB : ‖B‖ ≤ k) :
    ∃ U : E≃L[ℝ] E, (U : E→L[ℝ] E) = 1+B ∧ ‖(U.symm : E→L[ℝ] E)‖ ≤ (1-k)⁻¹ := by
  have hN : ‖-B‖ < 1 := by rw [norm_neg]; exact hB.trans_lt hk
  let u := Units.oneSub (-B) hN
  let U := ContinuousLinearEquiv.unitsEquiv ℝ E u
  have hU : (U : E→L[ℝ] E) = 1+B := by
    change 1 - (-B) = 1+B
    rw [sub_neg_eq_add]
  have hden : 0 < 1-k := sub_pos.mpr hk
  refine ⟨U,hU,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden.le) fun x => ?_⟩
  let y := U.symm x
  have hy : y + B y = x := by
    have hh : (U : E→L[ℝ] E) y = x := U.apply_symm_apply x
    rw [hU] at hh
    exact hh
  have he : y = x - B y := eq_sub_of_add_eq hy
  have hNorm : ‖y‖ ≤ ‖x‖ + k*‖y‖ := by
    calc
      ‖y‖ = ‖x-B y‖ := congrArg norm he
      _ ≤ ‖x‖+‖B y‖ := norm_sub_le _ _
      _ ≤ ‖x‖+k*‖y‖ := add_le_add_right
        ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg y))) _
  calc
    ‖y‖ ≤ ‖x‖/(1-k) := (le_div_iff₀ hden).2 (by linarith only [hNorm])
    _ = (1-k)⁻¹*‖x‖ := by rw [div_eq_inv_mul]

/-- Positive orientation from the entire near-identity straight homotopy. -/
theorem small_operator_det_pos {B : E→L[ℝ] E} (hB : ‖B‖ < 1) :
    0 < (1+B).det := by
  let f := fun t : ℝ => (1+t • B).det
  have hf : Continuous f := (det_differentiable (E:=E)).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hzero : f 0 = 1 := by
    change (1+(0:ℝ) • B).det = 1
    rw [zero_smul,add_zero]
    exact LinearMap.det_id
  have hone : f 1 = (1+B).det := by simp [f]
  by_contra! h
  have he : (0:ℝ) ∈ Icc (f 1) (f 0) := ⟨hone.symm ▸ h,by rw [hzero]; norm_num⟩
  obtain ⟨t,ht,hf0⟩ := intermediate_value_Icc' (show (0:ℝ)≤1 by norm_num) hf.continuousOn he
  have htB : ‖t • B‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg B) ht.2).trans_lt hB
  obtain ⟨U,hU,_⟩ := small_operator_inverse htB (le_refl _)
  have hn : ((U : E→L[ℝ] E)).det ≠ 0 := U.toLinearEquiv.isUnit_det'.ne_zero
  rw [hU] at hn
  exact hn hf0

omit [CompleteSpace E] in
/-- The trace bound uses the actual finite field dimension. -/
theorem trace_abs_le_finrank_opNorm (B : E→L[ℝ] E) :
    |LinearMap.trace ℝ E B.toLinearMap| ≤ (Module.finrank ℝ E:ℝ)*‖B‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hT : LinearMap.trace ℝ E B.toLinearMap = ∑ i, inner ℝ (b i) (B (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis B.toLinearMap]
    apply Fintype.sum_congr
    intro i
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis,b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
    rfl
  rw [hT]
  calc
    _ ≤ ∑ i, |inner ℝ (b i) (B (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖B‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖b i‖*‖B (b i)‖ := norm_inner_le_norm _ _
        _ = ‖B (b i)‖ := by rw [b.norm_eq_one i,one_mul]
        _ ≤ ‖B‖ := by simpa only [b.norm_eq_one i,mul_one] using B.le_opNorm (b i)
    _ = _ := by simp [nsmul_eq_mul]

/-- A fixed square-zero shear, including the paper's entire read
(X,A′) ↦ (X+D A′,A′), or one rank-one read row. -/
def squareZeroShear (N : E→L[ℝ] E) (hN : N*N=0) : E≃L[ℝ] E :=
  ContinuousLinearEquiv.unitsEquiv ℝ E
    ⟨1+N,1-N,by simp only [mul_sub,add_mul,one_mul,mul_one,hN,add_zero]; abel,
      by simp only [sub_mul,mul_add,one_mul,mul_one,hN]; abel⟩

set_option maxHeartbeats 500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem squareZeroShear_backward_norm (N : E→L[ℝ] E) (hN : N*N=0) :
    ‖((squareZeroShear N hN).symm : E→L[ℝ] E)‖ ≤ 1+‖N‖ := by
  change ‖(1 : E→L[ℝ] E)-N‖ ≤ _
  have h1 : ‖(1 : E→L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=E)
  exact (norm_sub_le (1 : E→L[ℝ] E) N).trans (add_le_add h1 le_rfl)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem rankOne_read_is_squareZero (d : E→L[ℝ] ℝ) (e : E) (hd : d e=0) :
    d.smulRight e * d.smulRight e = 0 := by
  ext x
  change d (d x • e) • e = 0
  simp [hd]

def baseComparison (Δ : E→E) (x : E) : E := x+Δ x

def outputComparison (S : E≃L[ℝ] E) (Δ : E→E) (x : E) : E :=
  S (baseComparison Δ x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem baseComparison_deriv (Δ : E→E) (hΔ : Differentiable ℝ Δ) :
    fderiv ℝ (baseComparison Δ) = fun x => 1+fderiv ℝ Δ x := by
  funext x
  change fderiv ℝ (id+Δ) x = _
  rw [fderiv_add differentiableAt_id (hΔ x),fderiv_id]
  rfl

set_option maxHeartbeats 600000 in
/-- The added fixed shear gives a constant in log|det|. The output test
direction is pushed back by the actual inverse tangent U⁻¹ S⁻¹, giving
one factor for the inverse trace and one for the tested direction. -/
theorem comparison_output_logJac_budget (S : E≃L[ℝ] E) {Δ : E→E}
    (hΔ : ContDiff ℝ 2 Δ) {k C : ℝ} (hk : k<1)
    (hK : ∀ x, ‖fderiv ℝ Δ x‖ ≤ k)
    {x : E} (hC : ‖fderiv ℝ (fderiv ℝ Δ) x‖ ≤ C) :
    ∃ U : E≃L[ℝ] E, fderiv ℝ (baseComparison Δ) x = (U : E→L[ℝ] E) ∧
        ‖(U.symm : E→L[ℝ] E)‖ ≤ (1-k)⁻¹ ∧
        ∀ w : E, |fderiv ℝ (fun y => Real.log |(fderiv ℝ (outputComparison S Δ) y).det|) x
          (U.symm (S.symm w))| ≤
          (Module.finrank ℝ E:ℝ)*C*((1-k)⁻¹)^2*‖(S.symm : E→L[ℝ] E)‖*‖w‖ := by
  have hDiff := hΔ.differentiable (by norm_num)
  let B := baseComparison Δ
  let J := fderiv ℝ B
  let K := (1-k)⁻¹
  have hK0 : 0 ≤ K := inv_nonneg.mpr (sub_pos.mpr hk).le
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ Δ) x)).trans hC
  have hB : Differentiable ℝ B := differentiable_id.add hDiff
  have hJ : J = fun y => 1+fderiv ℝ Δ y := baseComparison_deriv Δ hDiff
  have hPos (y : E) : 0 < (J y).det := by
    rw [hJ]
    exact small_operator_det_pos ((hK y).trans_lt hk)
  obtain ⟨U,hU,hUinv⟩ := small_operator_inverse hk (hK x)
  have hUJ : J x = (U : E→L[ℝ] E) := by rw [hJ,hU]
  have hDD : DifferentiableAt ℝ (fderiv ℝ Δ) x :=
    (hΔ.contDiffAt.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  let X := fderiv ℝ (fderiv ℝ Δ) x
  have hJd : HasFDerivAt J X x := by
    rw [hJ]
    exact hDD.hasFDerivAt.const_add 1
  have hS0 : (S : E→L[ℝ] E).det ≠ 0 := S.toLinearEquiv.isUnit_det'.ne_zero
  have hLog : (fun y => Real.log |(fderiv ℝ (outputComparison S Δ) y).det|) =
      (fun y => Real.log (J y).det + Real.log |(S : E→L[ℝ] E).det|) := by
    funext y
    change Real.log |(fderiv ℝ ((S : E→E) ∘ B) y).det| = _
    rw [fderiv_comp y S.differentiableAt (hB y),S.fderiv]
    change Real.log |LinearMap.det ((S : E→L[ℝ] E).toLinearMap.comp (J y).toLinearMap)| = _
    rw [LinearMap.det_comp,abs_mul]
    change Real.log (|(S : E→L[ℝ] E).det| * |(J y).det|) = _
    rw [abs_of_pos (hPos y),Real.log_mul (abs_ne_zero.mpr hS0) (hPos y).ne',add_comm]
  refine ⟨U,hUJ,hUinv,fun w => ?_⟩
  let v := U.symm (S.symm w)
  have hv : ‖v‖ ≤ K*(‖(S.symm : E→L[ℝ] E)‖*‖w‖) := by
    calc
      ‖v‖ ≤ ‖(U.symm : E→L[ℝ] E)‖ * ‖S.symm w‖ := (U.symm : E→L[ℝ] E).le_opNorm _
      _ ≤ K * (‖(S.symm : E→L[ℝ] E)‖ * ‖w‖) :=
        mul_le_mul hUinv ((S.symm : E→L[ℝ] E).le_opNorm w) (norm_nonneg _) hK0
  change |fderiv ℝ _ x v| ≤ _
  rw [hLog,fderiv_add_const,logDet_fderiv_apply hJd U hUJ (hPos x)]
  calc
    _ ≤ (Module.finrank ℝ E : ℝ)*‖(U.symm : E→L[ℝ] E).comp (X v)‖ :=
      trace_abs_le_finrank_opNorm _
    _ ≤ (Module.finrank ℝ E : ℝ)*(K*(C*‖v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul hUinv (((X.le_opNorm v)).trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg v))) (norm_nonneg _) hK0
    _ ≤ (Module.finrank ℝ E : ℝ)*(K*(C*(K*(‖(S.symm : E→L[ℝ] E)‖*‖w‖)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hC0) hK0) (by positivity)
    _ = _ := by unfold K; ring

end
end ColdStartV13.VisitComparisonChartBudget

open ColdStartV13.VisitComparisonChartBudget
#print axioms small_operator_inverse
#print axioms small_operator_det_pos
#print axioms trace_abs_le_finrank_opNorm
#print axioms squareZeroShear_backward_norm
#print axioms rankOne_read_is_squareZero
#print axioms comparison_output_logJac_budget
