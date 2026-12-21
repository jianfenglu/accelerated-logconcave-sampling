import ColdStartV13.VisitEdropInitialCompactPhase
import ColdStartV13.VisitEdropInitialConditionalMarks
import ColdStartV13.VisitEdropInitialRootGeometry
import ColdStartV13.VisitInitialCompactOperators
import ColdStartV13.VisitInitialSignedNeumann

namespace ColdStartV13.VisitEdropInitialCompactSigned
open Set Filter Finset MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitEdropInitialRootGeometry ColdStartV13.VisitEdropInitialConditionalMarks
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Ω" => (X×X)×(X×ArraySpace (Total p (h+1)+1) d)
local notation "O" => X×(X×X)
local notation "B₀" => ℝ×(ℝ×ℝ)

def forceTest (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (a : (ℝ×ℝ)×O) : ℝ :=
  inner ℝ (sourceZ Λ (VisitEdropInitialConditionalMarks.floor a.1.2) (a.2.1,a.2.2.2))
    (physicalForce F (a.1.1,(a.2.1,a.2.2.1)))

def traceTest (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (a : (ℝ×ℝ)×O) : ℝ :=
  contraction (sourceQ Λ (VisitEdropInitialConditionalMarks.floor a.1.2) (a.2.1,a.2.2.2))
    (physicalRootK F (a.1.1,(a.2.1,a.2.2.1)))

theorem forceTest_measurable (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hF : Continuous (physicalForce F)) :
    Measurable (forceTest F Λ) := by
  let r := fun a : (ℝ×ℝ)×O=>((a.1.2,a.2.1),a.2.2.2)
  let g := fun a : (ℝ×ℝ)×O=>(a.1.1,(a.2.1,a.2.2.1))
  have hr : Measurable r := by unfold r;fun_prop
  have hg : Measurable g := by unfold g;fun_prop
  exact (continuous_inner : Continuous (fun z : X×X=>inner ℝ z.1 z.2)).measurable.comp
    (((VisitEdropInitialConditionalMarks.score Λ).comp hr).prodMk (hF.measurable.comp hg))

theorem traceTest_measurable (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hK : Continuous (physicalRootK F)) :
    Measurable (traceTest F Λ) := by
  let r := fun a : (ℝ×ℝ)×O=>((a.1.2,a.2.1),a.2.2.2)
  let g := fun a : (ℝ×ℝ)×O=>(a.1.1,(a.2.1,a.2.2.1))
  have hr : Measurable r := by unfold r;fun_prop
  have hg : Measurable g := by unfold g;fun_prop
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  unfold traceTest contraction
  apply Finset.measurable_sum
  intro i _
  have hEval : Measurable (fun a=>physicalRootK F (g a) (b i)) :=
    ((hK.clm_apply continuous_const).measurable.comp hg)
  have ha := (q_eval Λ).comp (hr.prodMk hEval)
  exact (continuous_inner : Continuous (fun z : X×X=>inner ℝ z.1 z.2)).measurable.comp
    (measurable_const.prodMk ha)

def mean (Λ : Measure (X×X)) (test : (ℝ×ℝ)×O→ℝ) (a : B₀) : ℝ :=
  ∫ z : Ω,test ((a.1,a.2.2),VisitEdropInitialCompactPhase.read (p:=p) (h:=h) (a.2,z))
    ∂VisitEdropInitialCompactPhase.source Λ

theorem mean_measurable (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (test : (ℝ×ℝ)×O→ℝ) (ht : Measurable test) :
    Measurable (mean (p:=p) (h:=h) Λ test) := by
  let : IsProbabilityMeasure (Λ.map (Prod.swap : X×X→X×X)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (VisitEdropInitialCompactPhase.source (p:=p) (h:=h) Λ) := by
    unfold VisitEdropInitialCompactPhase.source
    infer_instance
  let Z := fun a : B₀×Ω=>(a.1.2,a.2)
  have hZ : Measurable Z := by unfold Z;fun_prop
  have hU : Measurable (fun a : B₀×Ω=>(a.1.1,a.1.2.2)) := by fun_prop
  have hJ := ht.comp (hU.prodMk (VisitEdropInitialCompactPhase.read_measurable.comp hZ))
  exact hJ.stronglyMeasurable.integral_prod_right'.measurable

/-- Exact expectation through the measured compact pushforward, for
all real tests. Both Bochner sides use the same extension off L¹. -/
theorem mean_eq (Λ : Measure (X×X)) (test : (ℝ×ℝ)×O→ℝ) (ht : Measurable test)
    (t s w : ℝ) :
    mean (p:=p) (h:=h) Λ test (t,(s,w)) =
      ∫ y,test ((t,w),y) ∂VisitEdropInitialCompactPhase.push (p:=p) (h:=h) Λ s w := by
  have hR : Measurable (fun z : Ω=>VisitEdropInitialCompactPhase.read (p:=p) (h:=h) ((s,w),z)) :=
    VisitEdropInitialCompactPhase.read_measurable.comp (measurable_const.prodMk measurable_id)
  have hT : Measurable (fun y : O=>test ((t,w),y)) :=
    ht.comp (measurable_const.prodMk measurable_id)
  exact (integral_map hR.aemeasurable hT.aestronglyMeasurable).symm

theorem signed_measurable {S₀ : Type*} [MeasurableSpace S₀] (m : ℕ) (f : S₀×ℝ→ℝ)
    (hf : Measurable f) :
    Measurable (fun a=>signedFejer m (fun t=>f (a,t))) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) (1/2))
  have hI : Measurable (fun a=>∫ t,f (a,t) ∂ν) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  unfold signedFejer
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
  refine hI.sub (Finset.measurable_sum _ (fun i _=>?_))
  exact measurable_const.mul (hf.comp (measurable_id.prodMk measurable_const))

/-- A measurable literal signed affine expression for the original
initial clock, retaining the leading force and inverse-root trace. -/
def value (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (a : ℝ×ℝ) : ℝ :=
  a.1*signedFejer p (fun t=>mean (p:=p) (h:=h) Λ (forceTest F Λ) (t,a))+
    a.1^2*signedFejer p (fun t=>mean (p:=p) (h:=h) Λ (traceTest F Λ) (t,a))

theorem value_measurable (F : Frame p q L X) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hF : Continuous (physicalForce F)) (hK : Continuous (physicalRootK F)) :
    Measurable (value (h:=h) F Λ) := by
  have hZ := mean_measurable (p:=p) (h:=h) Λ _ (forceTest_measurable F Λ hF)
  have hQ := mean_measurable (p:=p) (h:=h) Λ _ (traceTest_measurable F Λ hK)
  unfold value
  exact (measurable_fst.mul (signed_measurable p _ (hZ.comp measurable_swap))).add
    ((measurable_fst.pow_const 2).mul (signed_measurable p _ (hQ.comp measurable_swap)))

end
end ColdStartV13.VisitEdropInitialCompactSigned
#print axioms ColdStartV13.VisitEdropInitialCompactSigned.forceTest_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactSigned.traceTest_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactSigned.mean_measurable
#print axioms ColdStartV13.VisitEdropInitialCompactSigned.mean_eq
#print axioms ColdStartV13.VisitEdropInitialCompactSigned.value_measurable
