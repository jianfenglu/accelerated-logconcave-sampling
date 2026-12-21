import ColdStartV13.VisitEdropLocalNativeCovector
import ColdStartV13.VisitEdropLocalClockPayoff

namespace ColdStartV13.VisitEdropLocalNativePayoffBorel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitEdropLocalDeltaGeometry ColdStartV13.VisitEdropLocalNativeCovector
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "COV" => B→L[ℝ]ℝ

def delta (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×(Param d×Raw C)) : B :=
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  VisitEdropLocalDeltaGeometry.delta C hr.1 hr.2 (state C i a v,score C Λ i a ζ v.2)

theorem delta_measurable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (delta C Λ i a ζ) :=
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  (VisitEdropLocalDeltaGeometry.delta_measurable C hr.1 hr.2).comp
    ((state_measurable C i a).prodMk ((score_measurable C Λ i a ζ).comp measurable_snd))

theorem delta_eq (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×(Param d×Raw C)) :
    WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C (u C v.1) (Λ.condKernel v.2.1.1.2)
      v.2.1.1.2 i a false ζ (sRead v.2.1) (pRead v.2.1) v.2.2)=delta C Λ i a ζ v := by
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let b₀ := state C i a v
  let S := score C Λ i a ζ v.2
  let p₀ := ((render C i a v.2).1,(render C i a v.2).2)
  let D := trueDot C hr.1 hr.2 b₀
  let J := VisitEdropLocalLagGeometry.jacobian C hr.1 hr.2 b₀
  let V := velocity C p₀.1 hr.1 hr.2 p₀.2
  let K := skewScore C hr.1 hr.2 p₀.1 p₀.2 S
  have hPort (b : Bool) :
      VisitImpulseNativeDeltaEnergy.portDelta C (u C v.1) (Λ.condKernel v.2.1.1.2)
        v.2.1.1.2 i a false ζ (sRead v.2.1) (pRead v.2.1) v.2.2 b =
          projection b (D-J (V-K)) := by
    let Φ := VisitFreshFittedClock.clock b false C.frame hr.1 hr.2 p₀.1
    let t : ℝ := (VisitEdropLocalLagGeometry.clock v.1 : ℝ)
    have hT : deriv (fun τ=>Φ τ p₀.2) t=projection b D :=
      time_read C hr.1 hr.2 b₀ b
    have hJ : fderiv ℝ (Φ t) p₀.2=(projection b).comp J :=
      space_read C hr.1 hr.2 b₀ b
    change deriv (fun τ=>Φ τ p₀.2) t-fderiv ℝ (Φ t) p₀.2 V+
      fderiv ℝ (Φ t) p₀.2 K=projection b (D-J (V-K))
    rw [hT,hJ]
    simp only [ContinuousLinearMap.comp_apply,map_sub]
    abel
  have h₁ := hPort false
  have h₂ := hPort true
  exact Prod.ext h₁ h₂

def input (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×(Param d×Raw C)) : ℝ :=
  covector (score C Λ i a ζ v.2) (delta C Λ i a ζ v)

def lagTerm (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×(Param d×Raw C)) : ℝ :=
  lag C (u C v.1) (Λ.condKernel v.2.1.1.2) v.2.1.1.2 i a ζ
    (sRead v.2.1) (pRead v.2.1) v.2.2 (delta C Λ i a ζ v)

theorem joint (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (input C Λ i a ζ) ∧ Measurable (lagTerm C Λ i a ζ) := by
  have hE : Continuous (fun w : COV×B=>w.1 w.2) :=
    continuous_fst.clm_apply continuous_snd
  have hD := delta_measurable C Λ i a ζ
  have hsnd : Measurable (Prod.snd : ℝ×(Param d×Raw C)→Param d×Raw C) := measurable_snd
  have hI := covector_continuous.measurable.comp ((score_measurable C Λ i a ζ).comp hsnd)
  exact ⟨hE.measurable.comp (hI.prodMk hD),
    hE.measurable.comp ((lag_measurable C Λ i a ζ).prodMk hD)⟩

/-- The native real payoff includes two separately Borel actual signed
terms. Both retain the exact same physical velocity and raw tape. -/
theorem exact_payoff (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (v : ℝ×(Param d×Raw C)) :
    VisitImpulseNativeTrueAvSignedClock.payoff C (u C v.1) Λ i a ζ v.2=
      input C Λ i a ζ v+lagTerm C Λ i a ζ v := by
  unfold VisitImpulseNativeTrueAvSignedClock.payoff input lagTerm
  dsimp only
  rw [←covector_eq C Λ i a ζ v.2, delta_eq C Λ i a ζ v]

end
end ColdStartV13.VisitEdropLocalNativePayoffBorel
#print axioms ColdStartV13.VisitEdropLocalNativePayoffBorel.delta_eq
#print axioms ColdStartV13.VisitEdropLocalNativePayoffBorel.joint
#print axioms ColdStartV13.VisitEdropLocalNativePayoffBorel.exact_payoff
