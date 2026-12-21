import ColdStartV13.V0903TimePhysicalKL
import ColdStartV13.V0903TimeBorelEntropy
import ColdStartV13.V0903TimeBorelPair

namespace ColdStartV13.V0903TimeBorelPhysical
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap Set
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalRankLift (gain)
open VisitSubarrayCoordinates (spareCompletion)
open V0903TimePhysicalKL (integrand normalized activeMap mean)
open V0903TimeWindow (window)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimeScoreCoordinates (mark)
noncomputable section
variable {m d:ℕ} {Y Z:Type*} [MeasurableSpace Y] [MeasurableSpace Z]
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Bank" => ArraySpace (m+1) d
local notation "Tape" => (S×X)×X

theorem coeff (η:ℝ→Fin m→ℝ)(cη:Continuous η) : Continuous (fun t=>spareCompletion (η t)) := by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | cast j => simpa only [spareCompletion,Fin.snoc_castSucc,Function.comp_def] using (continuous_apply j).comp cη
  | last =>
    simp only [spareCompletion,Fin.snoc_last]
    exact (continuous_const.sub (continuous_finsetSum _ (fun j _=>((continuous_apply j).comp cη).pow 2))).sqrt

theorem reads (η:ℝ→Fin m→ℝ)(cη:Continuous η)(i:Fin m) :
    Continuous (fun t=>activeMap (d:=d) (η t)) ∧ Continuous (fun t=>mean (d:=d) (η t) i) := by
  let l:=VisitLiteralColumnVelocity.liftColumnCLM (m+1) d
  let r:(X→L[ℝ]Bank)≃ₗᵢ[ℝ](Bank→L[ℝ]X):=adjoint
  have hc:Continuous (fun t=>lift (d:=d) (spareCompletion (η t))):=l.continuous.comp (coeff η cη)
  have ac:Continuous (fun t=>activeMap (d:=d) (η t)):=(r.continuous.comp hc).clm_comp continuous_const
  exact ⟨ac,(((continuous_apply i).comp cη).smul ac).sub continuous_const⟩

set_option maxHeartbeats 700000 in
/-- Joint (time,precision,retained point) measurability for BOTH real
density versions in the signed equation. Works including the unsampled
upper endpoint and with no arbitrary precision-parameterized representative. -/
theorem normalized_borel (I:Set ℝ) (f:ℝ→S→ℝ) (hf:∀t∈I,Measurable (f t))
    (jf:∀t∈I,∀z,DifferentiableAt ℝ (fun u=>f u z) t)
    (η:ℝ→Fin m→ℝ)(cη:Continuous η)(i:Fin m)(c:ℝ)(base:S→L[ℝ]X)
    (q:Measure Z)[SFinite q](dropMap:Y×Z→Tape)(hd:Measurable dropMap):
    Measurable fun w:(I×ℝ)×Y=>
      normalized q dropMap (integrand f η i (gain w.1.2) c base) w.1.1.val w.2 := by
  let B:=I×ℝ
  let s:=fun v:B=>v.1.val
  let b:=fun v:B=>gain v.2
  have ms:Measurable s:=measurable_subtype_coe.comp measurable_fst
  have mb:Measurable b:=Real.continuous_sqrt.measurable.comp (measurable_snd.div (measurable_const.add measurable_snd))
  have C:=reads (d:=d) η cη i
  let A:=fun t:B=>base+c • mean (η (s t)) i
  let H:B→S→L[ℝ]X:=fun t=>b t • activeMap (η (s t))
  have ma:Measurable A:=(measurable_const (a:=base)).add ((C.2.measurable.comp ms).const_smul c)
  have mh:Measurable H:=mb.smul (C.1.measurable.comp ms)
  have ev (T:B→S→L[ℝ]X)(h:Measurable T):Measurable (fun z:B×S=>T z.1 z.2):=
    (show Continuous (fun w:(S→L[ℝ]X)×S=>w.1 w.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      ((h.comp measurable_fst).prodMk measurable_snd)
  have mF:=V0903TimeBorelWindow.source I f hf jf
  exact V0903TimeBorelWindow.normalized q dropMap hd (fun t:B=>f (s t))
    (mF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (fun t z=>A t z) (fun t z=>H t z) (ev A ma) (ev H mh)
    (fun t=>(c*η (s t) i)^2) (fun t=>1-(b t)^2)
    ((measurable_const.mul (((continuous_apply i).comp cη).measurable.comp ms)).pow_const 2)
    (measurable_const.sub (mb.pow_const 2))


/-- Using the probability measure supplied by the physical sign theorem
itself, with either normalized full or kept log on that Haar law. The
gain is included with its signed 1/β normalization and the proof never
selects a conditional score separately at each p. -/
theorem physical_pair {A:Type*}[MeasurableSpace A]
    [NormedAddCommGroup Y][NormedSpace ℝ Y][BorelSpace Y][FiniteDimensional ℝ Y]
    (n:Measure Y)[SFinite n](F:A→Y→ℝ)(mF:Measurable F.uncurry)(g:Y→ℝ)(mg:Measurable g)
    (P:A→Measure Y)(B:A→ℝ)(mB:Measurable B)(L R:X→L[ℝ]Y)
    (dom:∀t,P t=densityLaw n (F t) ∧ V0903TimeScoreCoordinates.Domain («X»:=X) n (F t) g):
    Measurable fun t=>(∫y,inner ℝ (mark (logRatio (F t) g) L y)
      (mark (logRatio (F t) g) R y) ∂P t)/(B t) := by
  have J:=V0903TimeBorelPair.actual n F mF (fun t=>(dom t).2.1) g mg
    (fun t=>(dom t).2.2.2.1.differentiable (by norm_num)) L R
  have eq:P=fun t=>densityLaw n (F t):=funext (fun t=>(dom t).1)
  rw [eq];exact J.div mB

end
end ColdStartV13.V0903TimeBorelPhysical
#assert_standard_axioms ColdStartV13.V0903TimeBorelPhysical.normalized_borel
#assert_standard_axioms ColdStartV13.V0903TimeBorelPhysical.physical_pair
