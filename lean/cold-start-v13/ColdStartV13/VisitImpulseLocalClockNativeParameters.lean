import ColdStartV13.VisitImpulseLocalClockNativeTestDefinitions
import ColdStartV13.VisitImpulseLocalNativeRenderState
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitImpulseNativeObservableBorel

/-! The actual jointly measurable Ω signed integrand at coefficient one.
The unconstrained measurable parametrization clamps only outside the
original length/precision supports; all selected evaluations agree literally. -/
namespace ColdStartV13.VisitImpulseLocalClockNativeParameters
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
open ColdStartV13.VisitImpulseLocalSkewTest ColdStartV13.VisitImpulseLocalClockIntegrandForm
open ColdStartV13.VisitImpulseLocalNativeRenderState ColdStartV13.VisitImpulseLocalNativeSignedBorel
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem joint_meas (C:Data d) (Λ:Measure (E×E)) [IsProbabilityMeasure Λ]
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) :
    Measurable (fun q:((ℝ×E)×ℝ)×ℝ=>signed C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2) ∧
    Measurable (fun q:((ℝ×E)×ℝ)×ℝ=>deltaSq C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2) ∧
    Measurable (fun q:((ℝ×E)×ℝ)×ℝ=>residualSq C Λ i a ζ (clip (1/16) q.1.1.1) q.1.1.2 (max 10 q.1.2) q.2) :=by
  let T:=((ℝ×E)×ℝ)×ℝ
  let x:=fun q:T=>q.1.1.2
  let t:=fun q:T=>q.2
  let p:=fun q:T=>max 10 q.1.2
  let s:=fun q:T=>clip (1/16) q.1.1.1
  let β:=fun q=>gain (p q)
  let g:=fun q=>s q*reduced C.p C.H ζ (nodeSlot C i a)
  let e:=fun q=>full (β q) (retained C.p C.H ζ (s q))
  have hx:Measurable x:=measurable_fst.fst.snd
  have ht:Measurable t:=measurable_snd
  have hp:Measurable p:=measurable_const.max measurable_fst.snd
  have hs:Measurable s:=(clip_meas _).comp measurable_fst.fst.fst
  have hg:Measurable g:=hs.mul_const _
  have hb:Measurable β:=by unfold β gain; fun_prop
  have hp₀(q:T):10≤p q:=le_max_left _ _
  have hb₀(q:T):0<β q:=(physical_gain (hp₀ q)).1
  have hβ(q:T):(β q)^2<1:=(physical_gain (hp₀ q)).2.2
  have hE(q:T):mass (e q)=(β q)^2:=by
    apply fixed_norm
    have hh:=clip_mem (show (0:ℝ)≤1/16 by norm_num) q.1.1.1
    calc
      _≤(s q)^2*2:=retained_mass C.p1 ζ _
      _≤1/2:=by nlinarith [hh.1,hh.2,mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
      _≤_:=VisitTerminalPhysicalPath.bound (hp₀ q)
  have ha(j:Fin (Total C.p C.H)):Measurable (fun q=>retained C.p C.H ζ (s q) j):=hs.mul_const _
  have he(j):Measurable (fun q=>e q j):=by
    induction j using Fin.lastCases with
    | cast j => simpa only [e,full,Fin.lastCases_castSucc] using ha j
    | last =>
      simp only [e,full,Fin.lastCases_last]
      exact (hb.pow_const 2 |>.sub (Finset.measurable_sum _ (fun i _=>(ha i).pow_const 2))).sqrt
  let K:=Λ.condKernel.comap x hx
  let l:=List.ofFn a.2
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let XW:T×Tape C→E×Z:=phase C i a x
  let S:T×Tape C→E:=score C K g β e
  let J:T×Tape C→Z:=current C hr.1 hr.2 XW S
  let D:T×Tape C→ℝ×(E×Z):=fun q=>(t q.1,XW q)
  have hX:Measurable XW:=phase_meas C i a x hx
  have hS:Measurable S:=score_meas C K g β hg hb hβ e he
  have hJ:Measurable J:=current_meas C hr.1 hr.2 XW hX S hS
  have hD:Measurable D:=(ht.comp measurable_fst).prodMk hX
  obtain ⟨hF,hΔ,hR⟩:=observed_meas C hr.1 hr.2 D hD J hJ S hS
  change Measurable (fun q:T×Tape C=>test C i a (K q.1) (x q.1) ζ (s q.1) (p q.1) (t q.1) q.2) at hF
  exact ⟨VisitImpulseSignedObservableBorel.integral K β hb hb₀ hβ e he hE _ hF,
    VisitImpulseNativeObservableBorel.integral K β hb hb₀ hβ e he hE _ (hΔ.norm.pow_const 2).ennreal_ofReal,
    VisitImpulseNativeObservableBorel.integral K β hb hb₀ hβ e he hE _ (hR.norm.pow_const 2).ennreal_ofReal⟩

end
end ColdStartV13.VisitImpulseLocalClockNativeParameters
#print axioms ColdStartV13.VisitImpulseLocalClockNativeParameters.joint_meas
