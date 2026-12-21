import ColdStartV13.ImplicitRowKernelExact

/-!
# Actual finite sum of signed gain-prefix operators and its kernel

The gain paths can include time-dependent endpoint coefficients
multiplying integrals of the gain tangents. The kernel below is
the exact represented compact-path operator, with the usual
absolute row-mass estimate.
-/

namespace ColdStartV13.ImplicitRowGainKernel

open Filter Set Finset MeasureTheory
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.ImplicitRowKernelExact
open scoped Topology

noncomputable section

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

def pathScalarMul (g : C(UnitInterval,ℝ)) :
    C(UnitInterval,E)→L[ℝ]C(UnitInterval,E) :=
  LinearMap.mkContinuous
    { toFun := fun v=>⟨fun t=>g t • v t,g.continuous.smul v.continuous⟩
      map_add' := fun v w=>by ext1 t; exact smul_add (g t) (v t) (w t)
      map_smul' := fun c v=>by ext1 t; exact smul_comm (g t) c (v t) }
    ‖g‖ (fun v=>by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      change ‖g t • v t‖≤‖g‖*‖v‖
      rw [norm_smul]
      exact mul_le_mul (g.norm_coe_le_norm t) (v.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _))

theorem pathScalarMul_eval (g : C(UnitInterval,ℝ)) (v : C(UnitInterval,E))
    (t : UnitInterval) : pathScalarMul g v t=g t • v t := rfl

def gainOperator (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ)
    (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume) :
    C(UnitInterval,E)→L[ℝ]C(UnitInterval,E) :=
  ∑ j,(pathScalarMul (g j)).comp (prefixCLM (A j) (hA j))

def gainKernel (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ) (i t : ℝ) :=
  ∑ j,g j (projIcc (0:ℝ) 1 zero_le_one i)*prefixWeight (A j) i t

omit [Fintype J] in
theorem prefixWeight_integrable_signed (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (i : ℝ) : Integrable (prefixWeight A i) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (hA.mono_set (Icc_subset_Icc_right (projIcc (0:ℝ) 1 zero_le_one i).2.2))

/-- The signed represented kernel is integrable on every row. -/
theorem gainKernel_integrable (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ)
    (hA : ∀ j, IntegrableOn (A j) (Icc 0 1) volume) (i : ℝ) :
    Integrable (gainKernel g A i) pathMeasure := by
  unfold gainKernel
  exact integrable_finsetSum _ fun j _=>
    ((prefixWeight_integrable_signed (A j) (hA j) i).mono_measure Measure.restrict_le_self).const_mul _

/-- Exactly representing the finite gain-prefix operator as a
single signed scalar row kernel. -/
theorem gainOperator_kernel (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ)
    (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume) (v : C(UnitInterval,E)) (i : ℝ) :
    gainOperator g A hA v (projIcc (0:ℝ) 1 zero_le_one i)=
      ∫ t,gainKernel g A i t • extend v t ∂pathMeasure := by
  let s := projIcc (0:ℝ) 1 zero_le_one i
  let I := Icc (0:ℝ) (s:ℝ)
  have hI (j : J) : Integrable (fun t=>prefixWeight (A j) i t • extend v t) pathMeasure :=
    ((prefixWeight_integrable_signed (A j) (hA j) i).mono_measure Measure.restrict_le_self).smul_bdd
      ‖v‖ (extend v).continuous.aestronglyMeasurable (Eventually.of_forall (extend_bound v))
  unfold gainOperator gainKernel
  simp only [_root_.sum_apply,ContinuousMap.sum_apply,ContinuousLinearMap.comp_apply,
    pathScalarMul_eval,prefixCLM_apply,sum_smul,mul_smul]
  have hJ (j : J) : Integrable (fun t=>g j s • (prefixWeight (A j) i t • extend v t)) pathMeasure :=
    Integrable.smul (g j s) (hI j)
  change _ = ∫ t,∑ j,g j s • (prefixWeight (A j) i t • extend v t) ∂pathMeasure
  rw [integral_finsetSum _ (fun j _=>hJ j)]
  apply sum_congr rfl
  intro j _
  rw [integral_smul]
  congr 1
  have he : (fun t=>prefixWeight (A j) i t • extend v t) =
      I.indicator (fun t=>A j t • extend v t) := by
    funext t
    by_cases ht : t∈I <;> simp [prefixWeight,I,s,ht]
  rw [he,integral_indicator measurableSet_Icc]
  unfold pathMeasure
  rw [Measure.restrict_restrict measurableSet_Icc]
  rw [inter_eq_left.mpr (Icc_subset_Icc_right s.2.2)]

/-- The exact absolute row mass is bounded by total variation of
the tangents times the corresponding endpoint sup norms. -/
theorem gainKernel_row_mass (g : J→C(UnitInterval,ℝ)) (A : J→ℝ→ℝ)
    (hA : ∀ j,IntegrableOn (A j) (Icc 0 1) volume) (i : ℝ) :
    (∫ t,|gainKernel g A i t| ∂pathMeasure) ≤
      ∑ j,‖g j‖ * ∫ t in Icc (0:ℝ) 1,|A j t| := by
  let s := projIcc (0:ℝ) 1 zero_le_one i
  have hI (j : J) : Integrable (fun t=>|prefixWeight (A j) i t|) pathMeasure :=
    (prefixWeight_integrable (A j) (hA j) i).mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫ t,∑ j, |g j s| *|prefixWeight (A j) i t| ∂pathMeasure := by
      apply integral_mono (gainKernel_integrable g A hA i).abs
        (integrable_finsetSum _ fun j _=>(hI j).const_mul _)
      intro t
      exact (abs_sum_le_sum_abs _ _).trans_eq
        (sum_congr rfl fun j _=>abs_mul _ _)
    _ = ∑ j, |g j s| *(∫ t,|prefixWeight (A j) i t| ∂pathMeasure) := by
      rw [integral_finsetSum _ (fun j _=>(hI j).const_mul _)]
      exact sum_congr rfl (fun j _=>integral_const_mul _ _)
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      have hM : (∫ t,|prefixWeight (A j) i t| ∂pathMeasure)≤
          ∫ t in Icc (0:ℝ) 1,|A j t| :=
        (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _=>abs_nonneg _))
          (prefixWeight_integrable (A j) (hA j) i)).trans
          (prefixWeight_mass (A j) (hA j) i)
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using (g j).norm_coe_le_norm s)
        hM (integral_nonneg (fun _=>abs_nonneg _)) (norm_nonneg _)

end
end ColdStartV13.ImplicitRowGainKernel
