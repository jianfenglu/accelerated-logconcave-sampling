import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.V0808GainNativeTangents
import ColdStartV13.VisitMeanForceJointVelocity

/-! Joint Borel properties of the two literal compact gain velocities.
Length clipping is only the same measurable extension already used
by the raw law, and the signed derivatives at the tested lengths are
the actual wide derivatives restricted to the kept labels. -/
namespace ColdStartV13.V0808GainVelocityBorel
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total bare)
open ColdStartV13.V0808GainRawKernel (s)
open ColdStartV13.VisitTerminalCharts (clip)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientPhysicalPath (mass dot retained tangent)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitMeanForceNativeSmoothPath (native_lift_sum)
open ColdStartV13.V0808UniformGainColumn (uniformRetained uniformDirection)
open ColdStartV13.V0808GainRawJoint (Tape score measurable_score)
open ColdStartV13.V0808GainRawCosts (perturb state)
open scoped ContDiff BigOperators
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "I" => select (p:=p) (h:=h)

def physical (ζ : Reduction p (h+1)) (s q : ℝ) (i : Fin (M p h)) : ℝ :=
  tangent (precisionGain q) (retained p (h+1) ζ s) (bare p (h+1) ζ) (I i)

def auxiliary (ζ : Reduction p (h+1)) (u : Icc (0:ℝ) 1)
    (s q : ℝ) (i : Fin (M p h)) : ℝ :=
  tangent (precisionGain q) (uniformRetained ζ s u) (uniformDirection ζ s) (I i)

theorem tangent_meas {T : Type*} [MeasurableSpace T] {n : ℕ} (β : T→ℝ)
    (hβ : Measurable β) (a b : T→Fin n→ℝ)
    (ha : ∀i,Measurable (fun t=>a t i)) (hb : ∀i,Measurable (fun t=>b t i))
    (j : Fin (n+1)) :
    Measurable (fun t=>tangent (β t) (a t) (b t) j) := by
  induction j using Fin.lastCases with
  | cast j => simpa only [tangent,Fin.lastCases_castSucc] using hb j
  | last =>
    have hM : Measurable (fun t=>mass (a t)) :=
      Finset.measurable_sum _ (fun i _=>(ha i).pow_const 2)
    have hD : Measurable (fun t=>dot (a t) (b t)) :=
      Finset.measurable_sum _ (fun i _=>(ha i).mul (hb i))
    simp only [tangent,Fin.lastCases_last]
    exact hD.neg.div ((hβ.pow_const 2).sub hM).sqrt

theorem physical_meas (ζ : Reduction p (h+1)) (i : Fin (M p h)) :
    Measurable (fun q : ℝ×ℝ=>physical ζ q.1 q.2 i) := by
  apply tangent_meas (fun q : ℝ×ℝ=>precisionGain q.2)
    (((measurable_snd.div (measurable_const.add measurable_snd))).sqrt)
  · intro j
    change Measurable (fun q : ℝ×ℝ=>q.1*bare p (h+1) ζ j)
    exact measurable_fst.mul measurable_const
  · intro j
    exact measurable_const

theorem auxiliary_meas (ζ : Reduction p (h+1)) (u : Icc (0:ℝ) 1) (i : Fin (M p h)) :
    Measurable (fun q : ℝ×ℝ=>auxiliary ζ u q.1 q.2 i) := by
  have hDir (j : Fin (Total p (h+1))) :
      Measurable (fun q : ℝ×ℝ=>uniformDirection ζ q.1 j) := by
    refine Fin.cases ?_ (fun k=>?_) j
    · exact measurable_const
    · refine Fin.addCases (fun l=>?_) (fun l=>?_) k
      · simpa only [uniformDirection,Fin.cases_succ,Fin.addCases_left] using
          (show Measurable (fun q : ℝ×ℝ=>q.1*ClockScheduledRetainedColumn.reduced p (h+1) ζ l) from measurable_fst.mul measurable_const)
      · simpa only [uniformDirection,Fin.cases_succ,Fin.addCases_right] using
          (show Measurable (fun _ : ℝ×ℝ=>(0:ℝ)) from measurable_const)
  apply tangent_meas (fun q : ℝ×ℝ=>precisionGain q.2)
    (((measurable_snd.div (measurable_const.add measurable_snd))).sqrt)
  · intro j
    refine Fin.cases ?_ (fun k=>?_) j
    · exact measurable_fst
    · change Measurable (fun q : ℝ×ℝ=>(u:ℝ)*uniformDirection ζ q.1 k.succ)
      exact measurable_const.mul (hDir k.succ)
  · exact hDir

theorem perturb_meas (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : ContDiff ℝ 3 E)
    (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (hw : ∀i,Measurable (fun q : ℝ×ℝ=>w q.1 q.2 i)) :
    Measurable (perturb C H Λ ζ E w) := by
  have hState : Measurable (state C H) := (measurable_take H).comp
    (measurable_fst.fst.snd.prodMk measurable_snd)
  have hS : Measurable (fun a : Tape C=>s a.1) :=
    (measurable_const.max (measurable_fst.fst.fst.min measurable_const))
  have hPair : Measurable (fun a : Tape C=>(s a.1,max 10 a.1.2)) :=
    hS.prodMk (measurable_const.max measurable_fst.snd)
  have hZ := measurable_score C Λ ζ
  let L (a : Tape C) := lift (w (s a.1) (max 10 a.1.2)) (score C Λ ζ a)
  have hL : Measurable L := by
    change Measurable (fun a : Tape C=>lift (w (s a.1) (max 10 a.1.2)) (score C Λ ζ a))
    have heq : (fun a : Tape C=>lift (w (s a.1) (max 10 a.1.2)) (score C Λ ζ a)) =
        (fun a : Tape C=>∑ i,w (s a.1) (max 10 a.1.2) i • lift (fun j=>if j=i then 1 else 0) (score C Λ ζ a)) :=
      funext (fun a=>native_lift_sum _ _)
    rw [heq]
    exact Finset.measurable_sum _ (fun i _=>((hw i).comp hPair).smul
      ((lift (fun j=>if j=i then 1 else 0)).continuous.measurable.comp hZ))
  have hD : Continuous (fderiv ℝ E) := hE.continuous_fderiv (by norm_num)
  change Measurable (fun a=> (fderiv ℝ E (state C H a) ((0:X),L a)).2-L a)
  have happ : Continuous (fun z : (State d (M C.p h)→L[ℝ]State d (M C.p h)) × State d (M C.p h) => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (measurable_snd.comp (happ.measurable.comp ((hD.measurable.comp hState).prodMk
    (measurable_const.prodMk hL)))).sub hL

#print axioms physical_meas
#assert_standard_axioms ColdStartV13.V0808GainVelocityBorel.physical_meas
#print axioms auxiliary_meas
#assert_standard_axioms ColdStartV13.V0808GainVelocityBorel.auxiliary_meas
#print axioms perturb_meas
#assert_standard_axioms ColdStartV13.V0808GainVelocityBorel.perturb_meas
end
end ColdStartV13.V0808GainVelocityBorel
