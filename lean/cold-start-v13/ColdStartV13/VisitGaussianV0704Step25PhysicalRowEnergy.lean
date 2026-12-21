import ColdStartV13.VisitGaussianV0704NativeRowProjectionLaw
import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitSparePhysical
import ColdStartV13.ApproxLMCTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open private ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.read_lift
  from ColdStartV13.VisitGaussianV0704NativeRowProjectionLaw

namespace ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.ComparisonPhysicalDraws
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open scoped RealInnerProductSpace

noncomputable section

theorem of_std {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (z : Ω→Space d) (hz : HasLaw z (stdGaussian (Space d)) μ) :
    MemLp z 2 μ ∧ lpNorm z 2 μ=Real.sqrt (d:ℝ) := by
  have hM := hz.memLp IsGaussian.memLp_two_id
  refine ⟨hM,?_⟩
  have hI : (∫ u, ‖z u‖^2 ∂μ)=(d:ℝ) := by
    calc
      _ = ∫ u : Space d, ‖u‖^2 ∂stdGaussian (Space d) :=
        hz.integral_comp (f:=fun u : Space d=>‖u‖^2) (by fun_prop)
      _ = _ := by simpa only [finrank_euclideanSpace_fin] using
        (ColdStartV13.ApproxLMCTransfer.stdGaussian_squared_norm (E:=Space d)).2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hM.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [hI,Real.sqrt_eq_rpow,one_div]

/-- The noise slot already used by the original cache carries finite L² and
a bound by |P|+√d, even at the root/spare indices. This is not a bound on a
new sampled Gaussian or on the whole ambient array. -/
theorem row {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m d : ℕ} (e : Fin m→ℝ) (he : ∑ k,e k^2=1) (j : Fin m) (P : Space d)
    (Z : Ω→ArraySpace m d) (hZ : HasLaw Z (stdGaussian (ArraySpace m d)) μ) :
    let G := fun ω=>readBlock j (replaceProjection (lift e) P (Z ω))
    MemLp G 2 μ ∧ lpNorm G 2 μ≤‖P‖+Real.sqrt (d:ℝ) := by
  dsimp only
  let A := (readBlock (d:=d) j).comp (remainder (lift e))
  let s := Real.sqrt (1-e j^2)
  let f : Space d→Space d := fun z=>s • z
  let H := fun ω=>A (Z ω)
  have hf : Measurable f := by fun_prop
  have hh : HasLaw H ((stdGaussian (Space d)).map f) μ := by
    refine ⟨A.continuous.measurable.comp_aemeasurable hZ.aemeasurable,?_⟩
    change μ.map ((A : ArraySpace m d→Space d) ∘ Z)=_
    rw [← AEMeasurable.map_map_of_aemeasurable A.continuous.aemeasurable hZ.aemeasurable,
      hZ.map_eq]
    exact residual_law (d:=d) e he j
  have hfM : MemLp f 2 (stdGaussian (Space d)) :=
    (IsGaussian.memLp_two_id : MemLp (id : Space d→Space d) 2 (stdGaussian (Space d))).const_smul s
  have hid : MemLp (id : Space d→Space d) 2 ((stdGaussian (Space d)).map f) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).2 hfM
  have hH := hh.memLp hid
  have hHenergy : lpNorm H 2 μ ≤Real.sqrt (d:ℝ) := by
    have hi := hh.integral_comp (f:=fun u : Space d=>‖u‖^2) (by fun_prop)
    change (∫ ω, ‖H ω‖^2 ∂μ)=_ at hi
    rw [integral_map hf.aemeasurable (by fun_prop)] at hi
    have hZΓ := (ColdStartV13.ApproxLMCTransfer.stdGaussian_squared_norm (E:=Space d)).2
    simp only [finrank_euclideanSpace_fin] at hZΓ
    simp only [f,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul,hZΓ] at hi
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    rw [hi,← one_div,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    have hs : s^2≤1 := by
      change (Real.sqrt (1-e j^2))^2≤1
      rw [Real.sq_sqrt (coefficient e he j).1]
      linarith [sq_nonneg (e j)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg d) hs
  let c := e j • P
  have hEq : (fun ω=>readBlock j (replaceProjection (lift e) P (Z ω))) =
      H+(fun _=>c) := by
    funext ω
    rw [replaceProjection_split,map_add,ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.read_lift]
    rfl
  rw [hEq]
  refine ⟨hH.add (memLp_const c),?_⟩
  refine (lpNorm_add_le hH (by norm_num)).trans ?_
  rw [lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero μ),probReal_univ,Real.one_rpow,mul_one]
  have hc : ‖c‖≤‖P‖ := by
    change ‖e j • P‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg P) (coefficient e he j).2
  linarith

/-- Root and every physical gain read at the originally conditioned array,
on the original global random realization. -/
theorem actual {p d : ℕ} (hp : 1≤p) (H t : ℕ) (g₁ g₂ : ℝ)
    (P : ColdStartV13.VisitController.Vec d) (j : Fin (actualCount p H)) :
    let G := fun ω=>readBlock j (conditionedPhysicalArray p H t g₁ g₂ P ω)
    MemLp G 2 (ColdStartV13.VisitGaussianSupply.baseMeasure d) ∧
      lpNorm G 2 (ColdStartV13.VisitGaussianSupply.baseMeasure d)≤‖(toLp 2 P : Space d)‖+Real.sqrt (d:ℝ) :=
  row _ _ (actualDirection_unit_sum hp H g₁ g₂) j (toLp 2 P) _
    (indexedArray_standard p t (actualCount p H))

end
end ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
#print axioms ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.residual_law
#print axioms ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.of_std
#print axioms ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.actual
