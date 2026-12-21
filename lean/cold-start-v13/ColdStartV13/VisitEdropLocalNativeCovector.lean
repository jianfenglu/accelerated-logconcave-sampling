import ColdStartV13.VisitEdropLocalDeltaGeometry
import ColdStartV13.VisitImpulseNativeTrueAvRead
import ColdStartV13.VisitTerminalBorelJets

namespace ColdStartV13.VisitEdropLocalNativeCovector
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvRead ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.VisitTerminalBorelSource ColdStartV13.VisitTerminalBorelJets
open ColdStartV13.VisitEdropLocalLagGeometry
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "COV" => B→L[ℝ]ℝ

def u (C : Data d) (t : ℝ) : C.ClockChoice := fun _ _=>clock t

def score (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (z₀ : Param d×Raw C) : X :=
  let β := gainRead z₀.1
  let e := coeff C ζ z₀.1
  let g := sRead z₀.1*reduced C.p C.H ζ (nodeSlot C i a)
  g • z (prior Λ z₀.1) β (normalizedRead β e z₀.2)

theorem score_measurable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (score C Λ i a ζ) := by
  let β := gainRead (d:=d)
  let e := coeff C ζ
  let g := fun v : Param d=>sRead v*reduced C.p C.H ζ (nodeSlot C i a)
  have hg : Measurable g :=
    (measurable_const.max (measurable_const.min (measurable_fst.comp measurable_fst))).mul_const _
  have hβ := gain_meas (d:=d)
  have hz := z_joint (prior Λ) β hβ (fun t=>(gain_bounds t).2)
  have hR := read_joint (d:=d) β hβ e (coeff_meas C ζ)
  exact (hg.comp measurable_fst).smul (hz.comp (measurable_fst.prodMk hR))

def covector (S : X) : COV := (innerSL ℝ S).comp (ContinuousLinearMap.snd ℝ X X)

theorem covector_continuous : Continuous (covector (d:=d)) :=
  (innerSL ℝ).continuous.clm_comp continuous_const

def state (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (v : ℝ×(Param d×Raw C)) : (ℝ×X)×B :=
  ((v.1,(render C i a v.2).1),(render C i a v.2).2)

theorem state_measurable (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Measurable (state C i a) := by
  have h := (render_meas C i a).comp (measurable_snd :
    Measurable (Prod.snd : ℝ×(Param d×Raw C)→(Param d×Raw C)))
  exact (measurable_fst.prodMk h.fst).prodMk h.snd

theorem covector_eq (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (y : Param d×Raw C) :
    covector (score C Λ i a ζ y)=
      input C (Λ.condKernel y.1.1.2) ζ (sRead y.1) (pRead y.1) (nodeSlot C i a) y.2 := by
  exact (VisitImpulseNativeDeltaFibre.retained_pA (Λ.condKernel y.1.1.2)
    (gainRead y.1) ζ (nodeSlot C i a) (sRead y.1) y.2).symm

/-- Both Borel covectors use the same true raw input p_A, chart phi0,
and original chronological physical centre. -/
theorem lag_measurable (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) :
    Measurable (fun v : ℝ×(Param d×Raw C)=>lag C (u C v.1) (Λ.condKernel v.2.1.1.2)
      v.2.1.1.2 i a ζ (sRead v.2.1) (pRead v.2.1) v.2.2) := by
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let A := fun v : ℝ×(Param d×Raw C)=>covector (score C Λ i a ζ v.2)
  have hA : Measurable A := covector_continuous.measurable.comp ((score_measurable C Λ i a ζ).comp measurable_snd)
  have hM := (measurable_adjoint C hr.1 hr.2).comp ((state_measurable C i a).prodMk hA)
  have he : (fun v : ℝ×(Param d×Raw C)=>hhatCLM (phi C hr.1 hr.2 (state C i a v).1)
      (A v) (state C i a v).2)=
      fun v : ℝ×(Param d×Raw C)=>lag C (u C v.1) (Λ.condKernel v.2.1.1.2)
        v.2.1.1.2 i a ζ (sRead v.2.1) (pRead v.2.1) v.2.2 := by
    funext v
    rw [show A v=input C (Λ.condKernel v.2.1.1.2) ζ (sRead v.2.1) (pRead v.2.1)
      (nodeSlot C i a) v.2.2 from covector_eq C Λ i a ζ v.2]
    rfl
  exact he ▸ hM

end
end ColdStartV13.VisitEdropLocalNativeCovector
#print axioms ColdStartV13.VisitEdropLocalNativeCovector.score_measurable
#print axioms ColdStartV13.VisitEdropLocalNativeCovector.covector_eq
#print axioms ColdStartV13.VisitEdropLocalNativeCovector.lag_measurable
