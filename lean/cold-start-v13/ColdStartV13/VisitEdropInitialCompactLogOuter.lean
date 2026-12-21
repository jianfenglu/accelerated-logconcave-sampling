import ColdStartV13.VisitEdropInitialCompactLogL1
import ColdStartV13.VisitEdropInitialPaidSignedQ

namespace ColdStartV13.VisitEdropInitialCompactLogMean
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitInitialEntropyInitialSignedAverage
open ColdStartV13.VisitEdropInitialPaidSignedQ ColdStartV13.VisitEdropInitialSignedSetup
open ColdStartV13.OuterTableColumns ColdStartV13.VisitGaussianDirection
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Literal independent outer length sample and its original bracket
price: no proxy conditional moment or new prior enters. -/
theorem actual_outer (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep step time : ℕ) :
    Integrable (A (h:=h) C depth ξ history jstep step time)
      ((baseMeasure d).prod (bracketMeasure (C.L:ℝ))) := by
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let Λ := phaseLaw C.frame depth ξ history (jstep+1)
  have hΛ := phaseLaw_hasMoment C.frame depth ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := hΛ.1
  let Z := Realization d×ℝ
  let s : Z→ℝ := fun v=>(sample C step v).1
  let w : Z→ℝ := fun v=>(sample C step v).2
  have hsw := sample_measurable C step
  have hS (v : Z) : s v∈Icc (0:ℝ) (1/16) :=
    sampleLength_small (readScalar v.1 step 0) (readScalar v.1 step 1)
  have hW (v : Z) : 10≤w v := (clip_bounds C v.2).1
  have hM := integrable (h:=h) ((baseMeasure d).prod π) C Λ hΛ.2 s w hsw.fst hsw.snd hS hW
  refine hM.congr (ae_of_all _ fun v=>?_ )
  let q : Setup d h := ⟨C,depth,ξ,history,jstep,time,readScalar v.1 step 0,readScalar v.1 step 1,w v⟩
  have hr : original q=mean (h:=h) C Λ (s v) (w v) := fixed q hξ (hW v)
  exact hr.symm

end
end ColdStartV13.VisitEdropInitialCompactLogMean
#print axioms ColdStartV13.VisitEdropInitialCompactLogMean.actual_outer
