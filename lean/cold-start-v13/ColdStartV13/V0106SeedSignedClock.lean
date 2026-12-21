import ColdStartV13.V0106SeedMarks
import ColdStartV13.VisitEdropInitialCompactSigned

/-! The compact Fejér anomaly is exactly zero at the original Gaussian
momentum entrance, including its inverse-Jacobian trace, not just small
after floor, clipping, or length averaging. -/
namespace ColdStartV13.V0106SeedSignedClock
open MeasureTheory ProbabilityTheory InnerProductSpace
open VisitArrayConditioning ComparisonTableTree VisitEdropInitialCompactSigned
open VisitInitialSignedNeumann VisitEdropInitialConditionalMarks VisitInitialRawMarkDerivative
open VisitInitialPhysicalPrefix VisitCoefficientReadJets VisitSparePhysical
open OuterTableColumns ClockScheduledRetainedColumn
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Ω" => (X×X)×(X×Y)

theorem actual (F : Frame p q L X) (ν : Measure X) [IsProbabilityMeasure ν] (s w : ℝ) :
    value (h:=h) F (ν.prod γ) (s,w)=0 := by
  let ga : Measure X := γ
  let : IsProbabilityMeasure ga := by dsimp only [ga]; infer_instance
  let R : Measure (X×Y) := ga.prod (stdGaussian Y)
  let : IsProbabilityMeasure R := by dsimp only [R]; infer_instance
  let : SFinite R := inferInstance
  let Λ := ν.prod ga
  let P := VisitEdropInitialCompactPhase.source (p:=p) (h:=h) Λ
  let read := fun o : Ω=>VisitEdropInitialCompactPhase.read (p:=p) (h:=h) ((s,w),o)
  let b := precisionGain (VisitEdropInitialConditionalMarks.floor w)
  have hb : b^2<1 := by
    have hp : 10≤VisitEdropInitialConditionalMarks.floor w := le_max_left _ _
    have hn : 0≤VisitEdropInitialConditionalMarks.floor w := by linarith
    have hd : 0<1+VisitEdropInitialConditionalMarks.floor w := by linarith
    unfold b precisionGain
    rw [Real.sq_sqrt (div_nonneg hn hd.le)]
    exact (div_lt_one₀ hd).2 (by linarith)
  have hs : P=(ga.prod ν).prod R := by
    unfold P VisitEdropInitialCompactPhase.source Λ R
    rw [Measure.prod_swap]
  have hv : ∀ᵐ o : Ω ∂P, ∀ y:X, sourceZ Λ (VisitEdropInitialConditionalMarks.floor w) ((read o).1,y)=0 ∧
      sourceQ Λ (VisitEdropInitialConditionalMarks.floor w) ((read o).1,y)=0 := by
    rw [hs]
    have hm := (Measure.quasiMeasurePreserving_snd (μ:=ga) (ν:=ν)).ae
      (V0106SeedMarks.entrance (d:=d) ν)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ga.prod ν)
      (ν:=R)).ae hm] with o ho
    obtain ⟨hz,hq⟩ := ho b hb
    intro y
    rw [sourceZ_eq,sourceQ_eq]
    change z ((ν.prod γ).condKernel o.1.2) b y=0 ∧ Q ((ν.prod γ).condKernel o.1.2) b y=0
    rw [hz,hq]
    simp
  have hForce (t : ℝ) : mean (p:=p) (h:=h) Λ (forceTest F Λ) (t,(s,w))=0 := by
    change (∫o,forceTest F Λ ((t,w),read o) ∂P)=0
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with o ho
    change forceTest F Λ ((t,w),read o)= (0:ℝ)
    unfold forceTest
    rw [(ho (read o).2.2).1,inner_zero_left]
  have hTrace (t : ℝ) : mean (p:=p) (h:=h) Λ (traceTest F Λ) (t,(s,w))=0 := by
    change (∫o,traceTest F Λ ((t,w),read o) ∂P)=0
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with o ho
    change traceTest F Λ ((t,w),read o)= (0:ℝ)
    unfold traceTest
    simp [VisitInitialPhysicalPrefix.contraction,(ho (read o).2.2).2]
  change s*signedFejer p (fun t=>mean (p:=p) (h:=h) Λ (forceTest F Λ) (t,(s,w)))+
    s^2*signedFejer p (fun t=>mean (p:=p) (h:=h) Λ (traceTest F Λ) (t,(s,w)))=0
  simp [hForce,hTrace,signedFejer]

end
end ColdStartV13.V0106SeedSignedClock
#assert_standard_axioms ColdStartV13.V0106SeedSignedClock.actual

#assert_standard_axioms ColdStartV13.V0106SeedSignedClock.actual
#print axioms ColdStartV13.V0106SeedSignedClock.actual
