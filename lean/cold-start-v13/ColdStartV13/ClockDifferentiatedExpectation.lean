import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A closed-clock differentiation principle. The defect starts from
zero, so an integrable uniform derivative envelope also controls the
defect itself by the mean value theorem; no separate LD bound on the
log-determinant is needed. -/
namespace ColdStartV13.ClockDifferentiatedExpectation
open Set MeasureTheory Filter
open scoped Topology ContDiff NNReal
noncomputable section

theorem differentiate_from_zero {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (J V : ℝ→A→ℝ) (C : A→ℝ)
    (hJ0 : ∀ a, J 0 a = 0)
    (hM : ∀ u ∈ Icc (0:ℝ) 1, AEStronglyMeasurable (J u) μ)
    (hVm : ∀ u ∈ Icc (0:ℝ) 1, AEStronglyMeasurable (V u) μ)
    (hC : Integrable C μ)
    (hCn : ∀ a, 0 ≤ C a)
    (hV : ∀ u ∈ Icc (0:ℝ) 1, ∀ a, ‖V u a‖ ≤ C a)
    (hD : ∀ u ∈ Icc (0:ℝ) 1, ∀ a, HasDerivAt (fun t => J t a) (V u a) u)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    Integrable (J t) μ ∧ Integrable (V t) μ ∧
      HasDerivAt (fun u => ∫ a, J u a ∂μ) (∫ a, V t a ∂μ) t := by
  have hti : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hJ : Integrable (J t) μ := hC.mono' (hM t hti) (Eventually.of_forall fun a => by
    have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hD u hu a).hasDerivWithinAt) (fun u hu => hV u hu a) h01 hti
    rw [hJ0 a,sub_zero,sub_zero,Real.norm_of_nonneg hti.1] at hh
    exact hh.trans (mul_le_of_le_one_right (hCn a) hti.2))
  refine ⟨hJ, ?_⟩
  have hn : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Filter.eventually_of_mem hn hM) hJ (hVm t hti)
    (Eventually.of_forall fun a u hu => hV u hu a) hC
    (Eventually.of_forall fun a u hu => hD u hu a)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def traceCLM : (E→L[ℝ] E)→L[ℝ]ℝ :=
  ({ toFun := fun D : E→L[ℝ] E => LinearMap.trace ℝ E D.toLinearMap
     map_add' := fun a b => by exact map_add _ _ _
     map_smul' := fun c a => by exact map_smul _ _ _ } : (E→L[ℝ] E)→ₗ[ℝ]ℝ).toContinuousLinearMap

theorem trace_abs_bound (D : E→L[ℝ] E) :
    |LinearMap.trace ℝ E D.toLinearMap| ≤ ‖traceCLM (E:=E)‖*‖D‖ :=
  (traceCLM (E:=E)).le_opNorm D

omit [FiniteDimensional ℝ E] in
theorem inverse_norm_bound (U : E≃L[ℝ] E) {D : E→L[ℝ] E} {k : ℝ}
    (hk : k<1) (hD : ‖D‖≤k) (hU : (U : E→L[ℝ] E) = 1-D) :
    ‖(U.symm : E→L[ℝ] E)‖ ≤ (1-k)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0≤(1-k)⁻¹)
  intro x
  have he := DFunLike.congr_fun hU (U.symm x)
  have he' : U.symm x = x+D (U.symm x) := by
    change U (U.symm x) = U.symm x - D (U.symm x) at he
    rw [U.apply_symm_apply] at he
    exact eq_add_of_sub_eq he.symm
  have h := calc
    ‖U.symm x‖ = ‖x+D (U.symm x)‖ := congrArg norm he'
    _ ≤ ‖x‖+‖D (U.symm x)‖ := norm_add_le _ _
    _ ≤ ‖x‖+k*‖U.symm x‖ := add_le_add_right
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) _
  rw [← div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr hk)]
  change ‖U.symm x‖*(1-k) ≤ ‖x‖
  nlinarith only [h]

end
end ColdStartV13.ClockDifferentiatedExpectation
