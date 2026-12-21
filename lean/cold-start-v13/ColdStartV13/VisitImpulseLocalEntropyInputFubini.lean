import ColdStartV13.VisitImpulseLocalClockRawFubini
import ColdStartV13.VisitImpulseLocalDeltaGGrowth
import ColdStartV13.VisitImpulseLocalEntropyInputSigned
import ColdStartV13.VisitImpulseLocalClockFibreMoments

/-! Commute the original native momentum input's signed clock and tape
integrals, with the physical source law and L² inputs unchanged. -/
namespace ColdStartV13.VisitImpulseLocalEntropyInputFubini
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalClockContributionBorel ColdStartV13.VisitImpulseLocalEntropyInputBridge
open ColdStartV13.VisitImpulseLocalRawMoments ColdStartV13.VisitTerminalCharts
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem paired_integrable {A:Type*} [MeasurableSpace A] (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (ρ:Measure A) [IsFiniteMeasure ρ] (XW:A→E×Z) (S:A→E) (J:A→Z)
    (hX:MemLp XW 2 ρ) (hS:MemLp S 2 ρ) (hJ:MemLp J 2 ρ):
    Integrable (fun q:A×ℝ=>inner ℝ (S q.1) (delta C hr hr1 (XW q.1).1 true q.2 (XW q.1).2 (J q.1)))
      (ρ.prod (volume.restrict (Ioc (0:ℝ) 1))) :=by
  obtain ⟨K,hK,hbound⟩:=VisitImpulseLocalDeltaGGrowth.actual C hr hr1
  let D:=fun y=>K*(1+‖XW y‖+‖J y‖)
  have hD:MemLp D 2 ρ:=(((memLp_const (1:ℝ)).add hX.norm).add hJ.norm).const_smul K
  let G:=fun y=>‖S y‖*D y
  have hG:Integrable G ρ:=by
    simpa only [Real.inner_apply,G,mul_comm] using VisitImpulseTestIntegrability.pair hS.norm hD
  let R:=volume.restrict (Ioc (0:ℝ) 1)
  let B:A×ℝ→(ℝ×(E×Z))×Z:=fun q=>((q.2,XW q.1),J q.1)
  have hX':AEStronglyMeasurable (fun q:A×ℝ=>(q.2,XW q.1)) (ρ.prod R):=
    measurable_snd.aestronglyMeasurable.prodMk hX.aestronglyMeasurable.comp_fst
  have hB:AEStronglyMeasurable B (ρ.prod R):=hX'.prodMk hJ.aestronglyMeasurable.comp_fst
  let F:=fun q:A×ℝ=>inner ℝ (S q.1) (delta C hr hr1 (XW q.1).1 true q.2 (XW q.1).2 (J q.1))
  let V:((ℝ×(E×Z))×Z)→E:=fun y=>delta C hr hr1 y.1.2.1 true y.1.1 y.1.2.2 y.2
  have hV:Continuous V:=VisitImpulseLocalDeltaGMeas.delta_cont C hr hr1
  have hVB:AEStronglyMeasurable (V ∘ B) (ρ.prod R):=hV.comp_aestronglyMeasurable hB
  have hS':AEStronglyMeasurable (fun q:A×ℝ=>S q.1) (ρ.prod R):=hS.aestronglyMeasurable.comp_fst
  have hP:AEStronglyMeasurable (fun q:A×ℝ=>inner ℝ (S q.1) ((V ∘ B) q)) (ρ.prod R):=hS'.inner hVB
  have hF:AEStronglyMeasurable F (ρ.prod R):=hP
  apply VisitImpulseLocalClockRawFubini.dominated ρ 1 F hF G hG
  intro q hq
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hbound q.2 ⟨hq.1.le,hq.2⟩ _ _ _) (norm_nonneg _))

set_option maxHeartbeats 350000 in
theorem actual (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (x:E) (hKL:klDiv (Λ.condKernel x) (stdGaussian E)≠⊤)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (hs:s∈Icc (0:ℝ) (1/16)) (hp:10≤p):
    let μ:=Λ.condKernel x
    let ρ:=VisitImpulseNativeTypedCovector.law C μ ζ s p
    (∫t in Ioc (0:ℝ) 1,∫y,payoff C μ x i a ζ s p t y ∂ρ)=signedRead C Λ i a ζ s x p :=by
  intro μ ρ
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j:=nodeSlot C i a
  let β:=gain p
  let e:=full β (retained C.p C.H ζ s)
  let XW:=fun y:Tape C=>(center C.frame x i.val l y,VisitImpulseFullArrayPair.pair (d:=d) j y)
  let S:=fun y:Tape C=>(s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let J:=fun y:Tape C=>velocity C (XW y).1 hr.1 hr.2 (XW y).2-
    skewScore C hr.1 hr.2 (XW y).1 (XW y).2 (S y)
  let F:=fun q:Tape C×ℝ=>inner ℝ (S q.1) (delta C hr.1 hr.2 (XW q.1).1 true q.2 (XW q.1).2 (J q.1))
  let R:=volume.restrict (Ioc (0:ℝ) 1)
  let P:=fun q:Tape C×ℝ=>payoff C μ x i a ζ s p q.2 q.1
  let : IsProbabilityMeasure ρ:=probability μ β e
  obtain ⟨hX,hS,hJ⟩:=VisitImpulseLocalClockFibreMoments.actual C μ hKL x i a ζ hs hp
  have hF:Integrable F (ρ.prod R):=paired_integrable C hr.1 hr.2 ρ XW S J hX hS hJ
  have ht:∀ᵐq:Tape C×ℝ ∂ρ.prod R,q.2∈Ioc (0:ℝ) 1:=
    (Measure.quasiMeasurePreserving_snd (μ:=ρ) (ν:=R)).ae (ae_restrict_mem measurableSet_Ioc)
  have hEq:P=ᵐ[ρ.prod R] F:=by
    filter_upwards [ht] with q hq
    have hclosed:q.2∈Icc (0:ℝ) 1:=⟨hq.1.le,hq.2⟩
    exact pointwise_time C μ x i a ζ s p q.1 q.2 hclosed
  have hP:Integrable P (ρ.prod R):=hF.congr hEq.symm
  rw [signed_eq C Λ i a ζ s x p]
  simp_rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  exact (integral_integral_swap (f:=fun y t=>payoff C μ x i a ζ s p t y) hP).symm

end
end ColdStartV13.VisitImpulseLocalEntropyInputFubini
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputFubini.paired_integrable
#print axioms ColdStartV13.VisitImpulseLocalEntropyInputFubini.actual
