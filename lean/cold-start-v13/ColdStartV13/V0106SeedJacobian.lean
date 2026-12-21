import ColdStartV13.VisitComparisonChartBudget
import ColdStartV13.StandardAxiomAudit

/-! A quantitative replacement, at the first step, for the raw determinant
compactness bound: no uncontrolled coefficient depending on the dimension. -/
namespace ColdStartV13.V0106SeedJacobian
open Set ColdStartV13.ClockJacobi ColdStartV13.VisitComparisonChartBudget
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem actual (B : E→L[ℝ]E) (hb : ‖B‖≤1/2) :
    |Real.log ((1+B).det)| ≤ 2*(Module.finrank ℝ E:ℝ)*‖B‖ := by
  let A := fun t:ℝ=>(1:E→L[ℝ]E)+t • B
  let f := fun t:ℝ=>Real.log (A t).det
  let C := 2*(Module.finrank ℝ E:ℝ)*‖B‖
  have h (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ∃ v : ℝ, HasDerivAt f v t ∧ ‖v‖≤C := by
    have H : ‖t • B‖≤1/2 := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg B) ht.2).trans hb
    obtain ⟨U,he,hi⟩ := small_operator_inverse (by norm_num : (1/2:ℝ)<1) H
    have hp : 0<(A t).det := small_operator_det_pos (H.trans_lt (by norm_num))
    have hd : HasDerivAt A B t := by
      simpa only [A,id_eq,one_smul] using ((hasDerivAt_id t).smul_const B).const_add (1:E→L[ℝ]E)
    have hdet := (det_differentiable (E:=E) (A t)).hasFDerivAt.comp_hasDerivAt t hd
    have hlog := hdet.log hp.ne'
    have he' : A t=(U:E→L[ℝ]E) := he.symm
    change HasDerivAt f (fderiv ℝ _ (A t) B/(A t).det) t at hlog
    rw [he',det_fderiv_apply,mul_div_cancel_left₀ _ (he' ▸ hp.ne')] at hlog
    refine ⟨_,hlog,?_⟩
    rw [Real.norm_eq_abs]
    have hI : ‖(U.symm:E→L[ℝ]E)‖≤2 := by norm_num at hi; exact hi
    calc
      _ ≤ (Module.finrank ℝ E:ℝ)*‖(U.symm:E→L[ℝ]E).comp B‖ := trace_abs_le_finrank_opNorm _
      _ ≤ (Module.finrank ℝ E:ℝ)*(2*‖B‖) := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hI (norm_nonneg B))) (by positivity)
      _ = C := by dsimp [C];ring
  let v := fun t : ℝ=> if ht:t∈Icc (0:ℝ) 1 then (h t ht).choose else 0
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (v t) t ∧ ‖v t‖≤C := by
    simpa only [v,dite_eq_left ht] using (h t ht).choose_spec
  have h1 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(hd t ht).1.hasDerivWithinAt) (fun t ht=>(hd t ht).2)
    ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  have f0 : f 0=0 := by
    change Real.log ((1:E→L[ℝ]E)+0 • B).det=0
    rw [zero_smul,add_zero,show (1:E→L[ℝ]E).det=1 from LinearMap.det_id,Real.log_one]
  simpa only [f0,sub_zero,f,A,one_smul,Real.norm_eq_abs,abs_one,mul_one,C] using h1

end
end ColdStartV13.V0106SeedJacobian
#assert_standard_axioms ColdStartV13.V0106SeedJacobian.actual
