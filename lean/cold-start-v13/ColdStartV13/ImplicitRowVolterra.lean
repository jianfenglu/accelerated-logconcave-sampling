import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The actual bounded Volterra row operator on compact paths

A signed integrable scalar density produces the prefix integral
in the gain equations. Its operator norm is bounded by the
absolute row mass, with no time-discretization limit.
-/

namespace ColdStartV13.ImplicitRowVolterra

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

abbrev UnitInterval := Set.Icc (0:ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (f : C(UnitInterval,E)) : C(ℝ,E) :=
  f.IccExtend (by norm_num : (0:ℝ)≤1)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extend_bound (f : C(UnitInterval,E)) (t : ℝ) :
    ‖extend f t‖≤‖f‖ := f.norm_coe_le_norm _

omit [CompleteSpace E] in
theorem integrable_prefix (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : C(UnitInterval,E)) (t : UnitInterval) :
    IntegrableOn (fun s=>A s • extend f s) (Icc 0 (t:ℝ)) volume := by
  have h : IntegrableOn (fun s=>A s • extend f s) (Icc 0 1) volume :=
    hA.smul_bdd ‖f‖ (extend f).continuous.aestronglyMeasurable
      (Eventually.of_forall (extend_bound f))
  exact h.mono_set (Icc_subset_Icc_right t.2.2)

def prefixFun (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : C(UnitInterval,E)) : C(UnitInterval,E) where
  toFun t := ∫ s in Icc 0 (t:ℝ), A s • extend f s
  continuous_toFun := (intervalIntegral.continuousOn_primitive_Icc
    (integrable_prefix A hA f ⟨1,by norm_num⟩)).domRestrict

omit [CompleteSpace E] in
theorem prefixFun_bound (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : C(UnitInterval,E)) :
    ‖prefixFun A hA f‖≤(∫ s in Icc (0:ℝ) 1,|A s|)*‖f‖ := by
  have hn : 0≤∫ s in Icc (0:ℝ) 1,|A s| := integral_nonneg (fun _=>abs_nonneg _)
  apply (ContinuousMap.norm_le _ (mul_nonneg hn (norm_nonneg _))).mpr
  intro t
  change ‖∫ s in Icc 0 (t:ℝ), A s • extend f s‖≤_
  have ht := integrable_prefix A hA f t
  have hA0 : IntegrableOn (fun s=>|A s|) (Icc 0 1) volume := hA.abs
  have ha := hA0.mono_set (Icc_subset_Icc_right t.2.2)
  calc
    _ ≤ ∫ s in Icc 0 (t:ℝ),‖A s • extend f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Icc 0 (t:ℝ), |A s| *‖f‖ := by
      apply integral_mono ht.norm (ha.mul_const _)
      intro s
      change ‖A s • extend f s‖≤|A s| *‖f‖
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (extend_bound f s) (abs_nonneg _)
    _ = (∫ s in Icc 0 (t:ℝ), |A s|)*‖f‖ := integral_mul_const _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact integral_mono_measure (Measure.restrict_mono (Icc_subset_Icc_right t.2.2) le_rfl)
        (Eventually.of_forall (fun _=>abs_nonneg _)) hA.abs

/-- Exact bounded linear prefix integration, including signed or
piecewise-defined integrable gain tangents. -/
def prefixCLM (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume) :
    C(UnitInterval,E)→L[ℝ]C(UnitInterval,E) :=
  LinearMap.mkContinuous
    { toFun := prefixFun A hA
      map_add' := fun f g=>by
        ext t
        change (∫ s in Icc 0 (t:ℝ), A s • extend (f+g) s) =
          (∫ s in Icc 0 (t:ℝ), A s • extend f s)+(∫ s in Icc 0 (t:ℝ), A s • extend g s)
        have h (s : ℝ) : extend (f+g) s=extend f s+extend g s := rfl
        simp_rw [h,smul_add]
        exact integral_add (integrable_prefix A hA f t) (integrable_prefix A hA g t)
      map_smul' := fun c f=>by
        ext t
        change (∫ s in Icc 0 (t:ℝ), A s • extend (c•f) s) =
          c • ∫ s in Icc 0 (t:ℝ), A s • extend f s
        have h (s : ℝ) : extend (c•f) s=c•extend f s := rfl
        simp_rw [h,smul_comm (A _ ) c]
        exact integral_smul c _ }
    (∫ s in Icc (0:ℝ) 1,|A s|) (prefixFun_bound A hA)

omit [CompleteSpace E] in
theorem prefixCLM_apply (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : C(UnitInterval,E)) (t : UnitInterval) :
    prefixCLM A hA f t = ∫ s in Icc 0 (t:ℝ),A s • extend f s := rfl

omit [CompleteSpace E] in
theorem prefixCLM_norm (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume) :
    ‖prefixCLM (E:=E) A hA‖≤∫ s in Icc (0:ℝ) 1,|A s| :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg (fun _=>abs_nonneg _)) _

end
end ColdStartV13.ImplicitRowVolterra
