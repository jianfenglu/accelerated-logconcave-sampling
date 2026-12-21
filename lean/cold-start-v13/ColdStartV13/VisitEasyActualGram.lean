import ColdStartV13.VisitHardAssocProjection
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitClockCurvatureInput
import ColdStartV13.VisitActualGibbsMixedEasy

namespace ColdStartV13.VisitEasyActualGram
open MeasureTheory ProbabilityTheory Filter Set Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardAssocProjection (product_assoc)
open ColdStartV13.OUGradientBudget ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_budget)
open scoped MeasureTheory ProbabilityTheory ENNReal RealInnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Ω" => (X×S)
local notation "Γ" => stdGaussian X

omit [DecidableEq I] in
theorem raw_read_map (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ] (t : ℝ) :
    MeasurePreserving (fun z : Ω => (z.1, observedPair t z.2)) (ν ⊗ₘ κ.prod (Kernel.const X Γ))
      (retainedLower (ν ⊗ₘ κ) t) := by
  let e : (S×X) ≃ᵐ Ω := MeasurableEquiv.prodAssoc
  have hA : MeasurePreserving e ((ν ⊗ₘ κ).prod Γ) (ν ⊗ₘ κ.prod (Kernel.const X Γ)) := product_assoc ν κ
  have hR : MeasurePreserving (retainedRead t) ((ν ⊗ₘ κ).prod Γ) (retainedLower (ν ⊗ₘ κ) t) :=
    ⟨retainedRead_fixed_measurable _,rfl⟩
  exact hR.comp (hA.symm e)

omit [DecidableEq I] in
theorem gram_raw_budget (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (a c v : ℝ) (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X→Y→L[ℝ]X) (hN : ContDiff ℝ 1 N) (w : ℝ→S→X) (hw : Measurable (Function.uncurry w))
    (E : ℝ) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
    let Z := fun p (z : Ω) => (z.1, observedPair (ouPrecisionClock c v p) z.2)
    let M := hNRoot J hJ N
    let g := fun s : ℝ×Ω => ∑ i, ‖(fderiv ℝ N s.2.1 (std i)).adjoint (w s.1 (Z s.1 s.2))‖^2
    (∀ᵐ p ∂ζ, let low := retainedLower (ν ⊗ₘ κ) (ouPrecisionClock c v p)
      let W := fun z : S => M z.1 (w p z)
      MemLp W 2 low ∧ (∫ z, ‖W z‖^2 ∂low)≤E) →
    Integrable g (ζ.prod μ) ∧ (∫ s, g s ∂ζ.prod μ)≤E := by
  intro ζ μ Z M g hP
  let U := fun s : ℝ×Ω => ‖M s.2.1 (w s.1 (Z s.1 s.2))‖^2
  have hz : Measurable (fun s : ℝ×Ω => (s.1,Z s.1 s.2)) := by
    unfold Z observedPair OUIntegratedMark.clock ouPrecisionClock
      VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hM := VisitPositionAugmentedHessian.hNRoot_continuous J hJ hPSD N hN
  have hh : Measurable (fun s : ℝ×Ω => M s.2.1 (w s.1 (Z s.1 s.2))) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      (((hM.comp (continuous_fst.comp continuous_snd)).measurable).prodMk (hw.comp hz))
  have hu : Measurable U := hh.norm.pow_const _
  have hg : Measurable g := by
    apply Finset.measurable_sum
    intro i _
    let A : (Y →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] Y) := adjoint
    have hA := A.continuous.comp (((apply ℝ (Y→L[ℝ]X) (std i)).continuous.comp
      (hN.continuous_fderiv one_ne_zero)).comp (continuous_fst.comp (continuous_snd : Continuous (Prod.snd : ℝ×Ω→Ω))))
    exact ((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.measurable.prodMk (hw.comp hz))).norm.pow_const _
  have hm (p : ℝ) := raw_read_map ν κ (ouPrecisionClock c v p)
  have hW (p : ℝ) : Measurable (fun z : S => ‖M z.1 (w p z)‖^2) :=
    ((continuous_fst.clm_apply continuous_snd).measurable.comp 
       ((hM.measurable.comp measurable_fst).prodMk (hw.comp (measurable_const.prodMk measurable_id)))).norm.pow_const _
  have hUE : ∀ᵐ p ∂ζ, Integrable (fun z => U (p,z)) μ ∧ (∫ z, U (p,z) ∂μ)≤E := by
    filter_upwards [hP] with p hp
    refine ⟨(hm p).integrable_comp_of_integrable (hp.1.integrable_norm_pow (p:=2) (by norm_num)),?_⟩
    have eq := integral_map_of_stronglyMeasurable (hm p).measurable (μ:=μ) (hW p).stronglyMeasurable
    rw [(hm p).map_eq] at eq
    exact eq.symm.le.trans hp.2
  have hprob : IsProbabilityMeasure ζ := by constructor; simp [ζ,Measure.restrict_apply,Real.volume_Icc]
  have hi : Integrable U (ζ.prod μ) := by
    apply (integrable_prod_iff hu.aestronglyMeasurable).2
    refine ⟨hUE.mono fun _ h => h.1,?_⟩
    have heq (p : ℝ) : (fun z => ‖U (p,z)‖) = fun z => U (p,z) := funext fun z =>
       Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [heq]
    exact (integrable_const E).mono' hu.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (hUE.mono fun p hp => (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).le.trans hp.2)
  have hdom (s : ℝ×Ω) : g s≤U s := by
    dsimp only [U,g,M]
    rw [hNRoot_budget J hJ hPSD N]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hgi := hi.mono' hg.aestronglyMeasurable (ae_of_all _ fun s =>
    (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).le.trans (hdom s))
  refine ⟨hgi,(integral_mono hgi hi hdom).trans ?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono_ae hi.integral_prod_left (integrable_const E) (hUE.mono fun _ hp => hp.2)).trans_eq (by simp)
end
end ColdStartV13.VisitEasyActualGram
#print axioms ColdStartV13.VisitEasyActualGram.raw_read_map
#print axioms ColdStartV13.VisitEasyActualGram.gram_raw_budget

