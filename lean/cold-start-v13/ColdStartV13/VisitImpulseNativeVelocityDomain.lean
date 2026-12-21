import ColdStartV13.VisitImpulseNativeVelocityGrowth
import ColdStartV13.VisitImpulseNativeLogScoreL2

namespace ColdStartV13.VisitImpulseNativeVelocityDomain
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitImpulseLocalRawFieldBaseL2 ColdStartV13.ClockWeightedDivergence
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- All ordinary full-array divergence-domain inputs for the signed
local log-loss, discharged on the genuine conditional source from
only its original Gaussian KL. No extra post-chart tail assumption. -/
theorem actual (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    let U := arrayV μ β e
    let V := v C hr.1 hr.2 (u i a) x i.val l j
    let W := fun y=>putPair j (V y)
    MemLp V 2 L ∧ MemLp W 2 L ∧ MemLp (fderiv ℝ U) 2 L ∧
      Integrable (fun y=>‖fderiv ℝ W y‖) L ∧ Integrable (divergence W) L ∧
      Integrable (fun y=>fderiv ℝ U y (W y)) L := by
  intro l hr j β e L U V W
  let : IsProbabilityMeasure L := VisitImpulseLocalRawMoments.probability μ β e
  have hRaw := VisitImpulseLocalRawMoments.array_second μ β e hKL
  have hScore := (VisitImpulseNativeLogScoreL2.actual μ hKL C.p1 ζ hs hp).1
  have hV : ContDiff ℝ 1 V :=
    VisitImpulseNativeRawVelocity.smooth C hr.1 hr.2 (u i a) x i.val l j
  obtain ⟨N,hN,hBound⟩ := VisitImpulseNativeVelocityGrowth.native C hr.1 hr.2 (u i a) x i.val l j
  have hV₂ : MemLp V 2 L := linear_growth_memLp hV.continuous.aestronglyMeasurable hRaw hN
    (fun y=>(hBound y).1)
  have hDV : MemLp (fderiv ℝ V) 2 L := linear_growth_memLp
    (hV.continuous_fderiv (by norm_num)).aestronglyMeasurable hRaw hN (fun y=>(hBound y).2)
  let Q := putPair (d:=d) j
  have hW₂ : MemLp W 2 L := Q.comp_memLp' hV₂
  let T : (Tape C→L[ℝ](X×X))→L[ℝ](Tape C→L[ℝ]Tape C) :=
    ContinuousLinearMap.compL ℝ (Tape C) (X×X) (Tape C) Q
  have hW'_eq : fderiv ℝ W=fun y=>T (fderiv ℝ V y) := by
    funext y
    exact (Q.hasFDerivAt.comp y ((hV.differentiable one_ne_zero) y).hasFDerivAt).fderiv
  have hW' : Integrable (fderiv ℝ W) L := by
    rw [hW'_eq]
    exact T.integrable_comp (hDV.integrable (by norm_num))
  have hU : ContDiff ℝ 1 U :=
    (actual_C2 μ (physical_gain hp).2.2 e).of_le (by norm_num)
  have hUB : Integrable (fun y=>‖fderiv ℝ U y‖^2+‖W y‖^2) L :=
    ((memLp_two_iff_integrable_sq_norm hScore.aestronglyMeasurable).mp hScore).add
      ((memLp_two_iff_integrable_sq_norm hW₂.aestronglyMeasurable).mp hW₂)
  have hM : AEStronglyMeasurable (fun y=>fderiv ℝ U y (W y)) L :=
    (((hU.continuous_fderiv (by norm_num)).clm_apply
      (Q.continuous.comp hV.continuous))).aestronglyMeasurable
  refine ⟨hV₂,hW₂,hScore,hW'.norm,(traceCLM (E:=Tape C)).integrable_comp hW',?_⟩
  refine hUB.mono' hM (ae_of_all _ fun y=>?_ )
  exact ((fderiv ℝ U y).le_opNorm (W y)).trans (by
    nlinarith [sq_nonneg (‖fderiv ℝ U y‖-‖W y‖)])

end
end ColdStartV13.VisitImpulseNativeVelocityDomain
#print axioms ColdStartV13.VisitImpulseNativeVelocityDomain.actual
