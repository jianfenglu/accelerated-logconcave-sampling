import ColdStartV13.VisitImpulseLocalDeltaGPairMeas
import ColdStartV13.VisitImpulseLocalObservedContribution
import ColdStartV13.VisitImpulseLocalNativeRenderState
import ColdStartV13.VisitImpulseSignedObservableBorel
import ColdStartV13.VisitTerminalPhysicalPath

/-! Joint Borel value of the original signed integrated local momentum
clock, with precisely the ancestor-dependent native parameter law.
Only the outside-support parameters are clamped. -/
namespace ColdStartV13.VisitImpulseLocalClockContributionBorel
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalNativeRenderState
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "H"=>(ℝ×E)×ℝ

theorem contribution_eq (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (s:ℝ) (x:E) (p:ℝ):
    VisitImpulseLocalClockOmegaFinal.contribution C Λ i a ζ s x p=
      ENNReal.ofReal |signedRead C Λ i a ζ s x p|:=rfl

set_option maxHeartbeats 350000 in
theorem signed_meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H):
    Measurable (fun h:H=>signedRead C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2)) :=by
  let x:H→E:=fun h=>h.1.2
  let p:H→ℝ:=fun h=>max 10 h.2
  let s:H→ℝ:=fun h=>clip (1/16) h.1.1
  let β:=fun h=>gain (p h)
  let g:=fun h=>s h*reduced C.p C.H ζ (nodeSlot C i a)
  let e:=fun h=>full (β h) (retained C.p C.H ζ (s h))
  have hx:Measurable x:=measurable_fst.snd
  have hp:Measurable p:=measurable_const.max measurable_snd
  have hs:Measurable s:=(clip_meas _).comp measurable_fst.fst
  have hg:Measurable g:=hs.mul_const _
  have hb:Measurable β:=by unfold β gain; fun_prop
  have hp₀(h:H):10≤p h:=le_max_left _ _
  have hb₀(h:H):0<β h:=(physical_gain (hp₀ h)).1
  have hβ(h:H):(β h)^2<1:=(physical_gain (hp₀ h)).2.2
  have hE(h:H):mass (e h)=(β h)^2:=by
    apply fixed_norm
    have hh:=clip_mem (show (0:ℝ)≤1/16 by norm_num) h.1.1
    calc
      _≤(s h)^2*2:=retained_mass C.p1 ζ _
      _≤1/2:=by nlinarith [hh.1,hh.2,mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
      _≤_:=VisitTerminalPhysicalPath.bound (hp₀ h)
  have ha(j:Fin (Total C.p C.H)):Measurable (fun h=>retained C.p C.H ζ (s h) j):=hs.mul_const _
  have he(j):Measurable (fun h=>e h j):=by
    induction j using Fin.lastCases with
    | cast j => simpa only [e,full,Fin.lastCases_castSucc] using ha j
    | last =>
      simp only [e,full,Fin.lastCases_last]
      exact (hb.pow_const 2 |>.sub (Finset.measurable_sum _ (fun i _=>(ha i).pow_const 2))).sqrt
  let K:=Λ.condKernel.comap x hx
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let XW:H×Tape C→E×Z:=phase C i a x
  let S:H×Tape C→E:=score C K g β e
  let J:H×Tape C→Z:=current C hr.1 hr.2 XW S
  have hX:Measurable XW:=phase_meas C i a x hx
  have hS:Measurable S:=score_meas C K g β hg hb hβ e he
  have hJ:Measurable J:=current_meas C hr.1 hr.2 XW hX S hS
  have hF:=VisitImpulseLocalDeltaGMeas.paired_meas C hr.1 hr.2 XW S J hX hS hJ
  exact VisitImpulseSignedObservableBorel.integral K β hb hb₀ hβ e he hE _ hF

theorem nonnegative_meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H):
    Measurable (fun h:H=>VisitImpulseLocalClockOmegaFinal.contribution C Λ i a ζ (clip (1/16) h.1.1) h.1.2 (max 10 h.2)) :=by
  simp_rw [contribution_eq]
  exact (continuous_abs.measurable.comp (signed_meas C Λ i a ζ)).ennreal_ofReal

end
end ColdStartV13.VisitImpulseLocalClockContributionBorel
#print axioms ColdStartV13.VisitImpulseLocalClockContributionBorel.signed_meas
#print axioms ColdStartV13.VisitImpulseLocalClockContributionBorel.nonnegative_meas
