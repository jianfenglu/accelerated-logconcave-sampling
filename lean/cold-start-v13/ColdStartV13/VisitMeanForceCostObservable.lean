import ColdStartV13.VisitMeanForceActionEnvelope
import ColdStartV13.VisitMeanForceRawCostBorel
import ColdStartV13.VisitMeanForceTableSliceBudget

/-! Joint explicit score and table bills over native length, centre
and precision. Borel extensions clip only outside the actual support. -/
namespace ColdStartV13.VisitMeanForceCostObservable
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => ℝ×(X×ℝ)

theorem table (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (fun q : A => VisitMeanForceTableSliceBudget.cost C t u ζ
      (Λ.condKernel q.2.1) q.2.1 (clip q.1) (max 10 q.2.2)) := by
  let xc : A→X := fun q=>q.2.1
  have hx : Measurable xc := measurable_fst.comp measurable_snd
  let K : Kernel A X := Λ.condKernel.comap xc hx
  have hrow (j : Discrete C.p C.H) : Measurable (fun q : A =>
      rowCost C t u (Λ.condKernel q.2.1) q.2.1 ζ (clip q.1) (max 10 q.2.2) (some j)) := by
    have h := VisitTerminalScheduledBorel.scheduled_joint C ht u K xc hx
      (fun _=>ζ) (fun q=>clip q.1) (fun q=>max 10 q.2.2)
      (fun _=>clip_mem _) (fun _=>le_max_left 10 _) (measurable_const.max (measurable_snd.comp measurable_snd))
      (fun _=>(clip_meas.comp measurable_fst).mul measurable_const) (some j)
    simpa only [K,xc,Kernel.comap_apply] using h
  convert Finset.measurable_sum _ (fun j _=>hrow j) using 1
  funext q
  exact VisitCoefficientSliceBudget.family C ht u (Λ.condKernel q.2.1) q.2.1 ζ
    (clip_mem q.1) (le_max_left 10 q.2.2) some

theorem score (C : Data d) (ζ : Reduction C.p C.H) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (fun q : A => VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel q.2.1)
      (clip q.1) (max 10 q.2.2)) := by
  let xc : A→X := fun q=>q.2.1
  have hx : Measurable xc := measurable_fst.comp measurable_snd
  let K : Kernel A X := Λ.condKernel.comap xc hx
  let B := fun q : A=>gain (max 10 q.2.2)
  let E := fun q : A=>full (B q) (retained C.p C.H ζ (clip q.1))
  have hB : Measurable B := by unfold B gain; fun_prop
  have hgain (q : A) := actual_gain_bounds (le_max_left (10:ℝ) q.2.2)
  have hE (j) : Measurable (fun q=>E q j) := by
    have hr (i : Fin (Total C.p C.H)) : Measurable (fun q : A=>retained C.p C.H ζ (clip q.1) i) :=
      (clip_meas.comp measurable_fst).mul measurable_const
    induction j using Fin.lastCases with
    | cast j => simpa only [E,full,Fin.lastCases_castSucc] using hr j
    | last =>
      simp only [E,full,Fin.lastCases_last]
      exact ((hB.pow_const 2).sub (Finset.measurable_sum _ (fun j _=>(hr j).pow_const 2))).sqrt
  have hlen (q : A) : (∑j,E q j^2)=(B q)^2 :=
    (initial_path C.p1 ζ (clip_mem q.1) (hgain q).2.2).1
  have hR := VisitTerminalBorelSource.read_joint (d:=d) B hB E hE
  let F := fun q : A×ArraySpace (Total C.p C.H+1) d =>
    ENNReal.ofReal (‖z (K q.1) (B q.1) (normalizedRead (B q.1) (E q.1) q.2)‖^2)
  have hF : Measurable F :=
    (((VisitTerminalBorelJets.z_joint K B hB (fun q=>(hgain q).2.1)).comp
      (measurable_fst.prodMk hR)).norm.pow_const 2).ennreal_ofReal
  have h := VisitMeanForceRawCostBorel.actual K B hB (fun q=>(hgain q).1)
    (fun q=>(hgain q).2.1) E hE hlen F hF
  simpa only [VisitMeanForceScoreBudget.cost,K,xc,Kernel.comap_apply,B,E,F] using h

end
end ColdStartV13.VisitMeanForceCostObservable
#print axioms ColdStartV13.VisitMeanForceCostObservable.table
#print axioms ColdStartV13.VisitMeanForceCostObservable.score
