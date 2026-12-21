import ColdStartV13.VisitImpulseNativeTrueAvClock
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Joint L¹ of the genuine sampled conditional defect rate.
Only its verified native envelope is used. It neither identifies nor
prices the signed p_A/lag split. -/
namespace ColdStartV13.VisitEdropLocalRateMean
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvClock ColdStartV13.VisitImpulseClockMeasurable
open ColdStartV13.ExponentialSquareMoment
open scoped ProbabilityTheory
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) 1

def rateCut (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    ℝ×(Param d×Raw C)→ℝ :=
  (Prod.fst ⁻¹' I).indicator (Function.uncurry (rate C i a))

def mean (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×Param d) : ℝ :=
  ∫ y,rateCut C i a (v.1,(v.2,y)) ∂tape C Λ ζ v.2

theorem mean_eq (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (v : ℝ×Param d) (ht : v.1∈I) :
    mean C Λ i a ζ v = ∫ y,rate C i a v.1 (v.2,y) ∂tape C Λ ζ v.2 := by
  unfold mean
  apply integral_congr_ae (ae_of_all _ (fun y=>?_))
  unfold rateCut
  exact indicator_of_mem
    (show (v.1,(v.2,y)) ∈ (Prod.fst ⁻¹' I) from ht) _

/-- The actual native unattenuated chart rate is jointly measurable
and integrable after its exact conditional expectation. The bound
uses the native envelope on this same original joint tape. -/
theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (mean C Λ i a ζ) ∧
      Integrable (mean C Λ i a ζ)
        ((volume.restrict (Ioc (0:ℝ) 1)).prod (parameters C step Λ)) := by
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  let P := parameters C step Λ
  let K := tape C Λ ζ
  let : IsFiniteMeasure τ := by
    unfold τ
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let L : Kernel (ℝ×Param d) (Raw C) :=
    Kernel.comap K (fun z : ℝ×Param d=>z.2) measurable_snd
  let : IsMarkovKernel L := by unfold L; infer_instance
  have H := envelope C Λ hΛ step ζ i a
  obtain ⟨hj,hd,_,D,hD,hD₀,hB⟩ := H
  have hI : MeasurableSet I := measurableSet_Icc
  have hm : Measurable (rateCut C i a) :=
    VisitImpulseClockMeasurable.joint (Function.uncurry (logAt C i a))
      hj I hI (Function.uncurry (rate C i a)) hd
  let F := fun z : (ℝ×Param d)×Raw C=>rateCut C i a (z.1.1,(z.1.2,z.2))
  have hF : Measurable F :=
    hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hM : Measurable (mean C Λ i a ζ) := by
    have h := (hF.stronglyMeasurable.integral_kernel_prod_right' (κ:=L)).measurable
    unfold mean
    change Measurable (fun v : ℝ×Param d=>∫ y,rateCut C i a (v.1,(v.2,y)) ∂tape C Λ ζ v.2)
    simpa only [F,L,Kernel.comap_apply,K] using h
  have hD' : Integrable D (P ⊗ₘ K) := hD
  obtain ⟨hDa,hDb⟩ := (Measure.integrable_compProd_iff hD'.aestronglyMeasurable).1 hD'
  have hInt : Integrable (fun z : ℝ×Param d=>∫ y,‖D (z.2,y)‖ ∂K z.2) (τ.prod P) :=
    hDb.comp_snd τ
  refine ⟨hM,hInt.mono' hM.aestronglyMeasurable ?_⟩
  have hA : ∀ᵐ z : ℝ×Param d ∂τ.prod P, Integrable (fun y => D (z.2,y)) (K z.2) :=
    Measure.quasiMeasurePreserving_snd.ae hDa
  filter_upwards [hA] with z hz
  change ‖∫ y,F (z,y) ∂K z.2‖ ≤ ∫ y,‖D (z.2,y)‖ ∂K z.2
  have hFz : Measurable (fun y=>F (z,y)) := hF.comp (measurable_const.prodMk measurable_id)
  have hbnd (y : Raw C) : ‖F (z,y)‖ ≤ ‖D (z.2,y)‖ := by
    change ‖rateCut C i a (z.1,(z.2,y))‖ ≤ _
    by_cases ht : z.1∈I
    · unfold rateCut
      rw [indicator_of_mem (show (z.1,(z.2,y)) ∈ (Prod.fst ⁻¹' I) from ht),
        Real.norm_of_nonneg (hD₀ (z.2,y))]
      exact hB z.1 ht (z.2,y)
    · unfold rateCut
      rw [indicator_of_notMem (show (z.1,(z.2,y)) ∉ (Prod.fst ⁻¹' I) from ht),norm_zero]
      exact norm_nonneg _
  have hbnd' (y : Raw C) : ‖F (z,y)‖≤D (z.2,y) :=
    (hbnd y).trans_eq (Real.norm_of_nonneg (hD₀ (z.2,y)))
  have hJ : Integrable (fun y=>F (z,y)) (K z.2) :=
    hz.mono' hFz.aestronglyMeasurable (ae_of_all _ hbnd')
  exact (norm_integral_le_integral_norm _).trans (integral_mono hJ.norm hz.norm hbnd)

end
end ColdStartV13.VisitEdropLocalRateMean
#print axioms ColdStartV13.VisitEdropLocalRateMean.mean_eq
#print axioms ColdStartV13.VisitEdropLocalRateMean.actual
