import ColdStartV13.OUIntegratedMark
import ColdStartV13.GaussianHilbertSchmidt
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The actual OU conditional mean and its Hilbert–Schmidt time budget. -/
namespace ColdStartV13.OUGradientBudget
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling ColdStartV13.OUIntegratedMark
open ColdStartV13.GaussianHilbertSchmidt
open scoped ENNReal Topology MeasureTheory ProbabilityTheory
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

local notation "Ω" => (E×E)×E

/-- The OU observation without the unused fresh Gaussian coordinate. -/
def observedPair (t : ℝ) (z : E×E) : E :=
  Real.exp (-t) • (z.1+Real.sqrt (clock t) • z.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_observedPair (t : ℝ) : Continuous (observedPair (E:=E) t) := by
  unfold observedPair
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The heat-coordinate observable is exactly the OU sample with the stated
coefficient of the independent Gaussian. -/
theorem observedPair_eq_ou {t : ℝ} (ht : 0 ≤ t) (z : E×E) :
    observedPair t z = Real.exp (-t) • z.1 + Real.sqrt (1-Real.exp (-2*t)) • z.2 := by
  have hC : 0 ≤ clock t := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hR : 0 ≤ 1-Real.exp (-2*t) := by
    apply sub_nonneg.mpr
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hS : Real.exp (-t)*Real.sqrt (clock t) = Real.sqrt (1-Real.exp (-2*t)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hR,← Real.exp_nat_mul]
    norm_num
    rw [clock,mul_sub,mul_one,← Real.exp_add]
    rw [show -(2*t)+2*t = 0 by ring,Real.exp_zero]
  rw [observedPair,smul_add,smul_smul,hS]

omit [FiniteDimensional ℝ E] in
/-- The true OU observable generates the same sigma-algebra as its heat
observation. The positive scalar is deterministic for fixed time. -/
theorem comap_ouObserved_eq_early (t : ℝ) :
    (inferInstance : MeasurableSpace E).comap (ouObserved (E:=E) t) =
      (inferInstance : MeasurableSpace E).comap (early (E:=E) (clock t)) := by
  let Y := early (E:=E) (clock t)
  let O := ouObserved (E:=E) t
  have hO : O = (fun x : E => Real.exp (-t) • x) ∘ Y := rfl
  have hY : Y = (fun x : E => Real.exp t • x) ∘ O := by
    funext z
    change _ = Real.exp t • (Real.exp (-t) • _)
    rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  change (inferInstance : MeasurableSpace E).comap O = (inferInstance : MeasurableSpace E).comap Y
  have hs (a : ℝ) : Measurable (fun x : E => a • x) :=
    (continuous_const.smul continuous_id).measurable
  apply le_antisymm
  · rw [hO,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hs _).comap_le
  · nth_rw 1 [hY]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hs _).comap_le

/-- The rescaled heat posterior really is the conditional expectation
given the OU observation. -/
theorem ouMark_eq_condExp {p : Measure E} [IsProbabilityMeasure p] {f : E → F}
    (hfM : StronglyMeasurable f) (hf : Integrable f p) {t : ℝ} (ht : 0 < t) :
    (coupledLaw p)[fun z => f (priorPoint z) |
      (inferInstance : MeasurableSpace E).comap (ouObserved t)] =ᵐ[coupledLaw p]
      fun z => ouMark p f t (ouObserved t z) := by
  have hC : 0 < clock t := by
    unfold clock
    simpa [sub_pos] using (Real.exp_lt_exp.mpr (by linarith : (0:ℝ) < 2*t))
  have hm : Measurable (early (E:=E) (clock t)) := by
    have hE : Continuous (early (E:=E) (clock t)) := by unfold early; fun_prop
    exact hE.measurable
  have hp : Measurable (priorPoint : Ω → E) := measurable_fst.comp measurable_fst
  let : IsProbabilityMeasure (coupledLaw p) := by unfold coupledLaw; infer_instance
  rw [comap_ouObserved_eq_early]
  refine (condExp_eq_posterior_of_joint (coupledLaw p) p hp hm
    (Real.sqrt_pos.mpr hC) (coupled_early_joint p (clock t)) hfM hf).trans ?_
  refine Eventually.of_forall fun z => ?_
  have hy : Real.exp t • ouObserved t z = early (clock t) z := by
    rw [ouObserved,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  simp only [ouMark,heatMark,hy]

section FiniteMark
variable [FiniteDimensional ℝ F]

/-- The finite-dimensional actual OU gradient energy on its observation
product, with an exact Hilbert–Schmidt norm. -/
theorem ou_gradient_budget {p : Measure E} [IsProbabilityMeasure p] {f : E→F}
    (hfM : StronglyMeasurable f) (hf : MemLp f 2 p) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : E×E,
        ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark p f t) (observedPair t z)))
        ∂(p.prod (stdGaussian E))) ≤ ENNReal.ofReal (∫ x, ‖f x‖^2 ∂p) := by
  have hEq (t : ℝ) :
      (∫⁻ z : Ω, ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2)
        ∂(coupledLaw p)) =
      ∫⁻ z : E×E, ENNReal.ofReal (2*hsSq (fderiv ℝ (ouMark p f t) (observedPair t z)))
        ∂(p.prod (stdGaussian E)) := by
    let : MeasurableSpace F := borel F
    let : BorelSpace F := ⟨rfl⟩
    let : MeasurableSpace (E →L[ℝ] F) := borel (E →L[ℝ] F)
    let : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩
    let L := fun z : E×E => fderiv ℝ (ouMark p f t) (observedPair t z)
    have hLm : Measurable L :=
      (measurable_fderiv ℝ (ouMark p f t)).comp (continuous_observedPair t).measurable
    have hE : Continuous (fun z : (E →L[ℝ] F)×E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hm : Measurable (fun z : Ω => ENNReal.ofReal (2*‖L z.1 z.2‖^2)) :=
      (measurable_const.mul ((hE.measurable.comp ((hLm.comp measurable_fst).prodMk
        measurable_snd)).norm.pow_const 2)).ennreal_ofReal
    change (∫⁻ z : Ω, ENNReal.ofReal (2*‖L z.1 z.2‖^2) ∂(coupledLaw p)) = _
    rw [coupledLaw,lintegral_prod _ hm.aemeasurable]
    exact lintegral_congr (fun z => gaussian_lintegral_hsSq (L z))
  calc
    _ = (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : Ω,
      ENNReal.ofReal (2*‖fderiv ℝ (ouMark p f t) (ouObserved t z) z.2‖^2)
        ∂(coupledLaw p)) := lintegral_congr (fun t => (hEq t).symm)
    _ ≤ _ := ou_mark_integrated_direction hfM hf

end FiniteMark
end
end ColdStartV13.OUGradientBudget
