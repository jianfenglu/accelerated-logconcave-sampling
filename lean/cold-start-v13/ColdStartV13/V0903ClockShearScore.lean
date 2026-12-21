import ColdStartV13.V0903PhysicalNextLaw
import ColdStartV13.V0903ClockShearVector
import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.V0808SharpPositionDensity

/-! The post-shear position mark used in the pre-refresh pairing is the
derivative of the actual joint (x,O₀) density on the original physical
tree. The density exists and is smooth and positive; it is not assumed. -/
namespace ColdStartV13.V0903ClockShearScore
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalFrozenSide (slot side)
open ColdStartV13.VisitTerminalPaddedFrame (ncol act)
open ColdStartV13.V0903PhysicalNextLaw (coeff rootRow)
open ColdStartV13.VisitEdropNativeImpulseMap (chartMap)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0903PhysicalD2 (shear)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.KineticSourcePhaseClock (actualShiftedPhase)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808RetainedFisherRealization (mark)
noncomputable section
variable {d h:ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem actual (D:Data d)(hh:h≤D.k)(ξ:ℝ)(hist:ℕ→ℝ×ℝ)(step time:ℕ){p:ℝ}(hp:0<p)
    (V:X→ℝ):
    let g:=hist (step+1)
    let η:=coeff D.p h g.1 g.2
    let i:=rootRow D.p h
    let b:=ScheduledComparisonLaw.length g.1 g.2
    let μ:=(VisitEdropNativeLawInput.source (h:=h) D.frame ξ hist step time g.1 g.2).map (chartMap D.frame g.1 g.2)
    let Q:=actualShiftedPhase D.frame h ξ hist (step+1)
    let ν:=draw (μ.prod (stdGaussian X)) (shear (1/2) ∘ side (ncol η i)) (slot (act η)) (precisionGain p)
    ∃a:S→ℝ,ContDiff ℝ 2 a ∧ (∀z,0<a z) ∧
      ν=((volume:Measure X).prod volume).withDensity (fun z=>ENNReal.ofReal (a z)) ∧
      position a V=ᵐ[ν] mark Q b 0 p V:=by
  intro g η i b μ Q ν
  have e:=V0903PhysicalNextLaw.actual D hh ξ hist step time (precisionGain p)
  have hb:0<b:=ScheduledComparisonLaw.length_pos _ _
  have r:=V0808SharpPositionDensity.actual Q hb 0 hp V
  refine ⟨_,r.1,r.2.1,e.trans r.2.2.1,?_⟩
  rw [show ν=_ from e]
  exact r.2.2.2

/-- Exactly the uₓ named by the original entropy derivative; its two
arguments are the corresponding positive projected Haar densities. -/
theorem time_mark (F G:S→ℝ)(dF:Differentiable ℝ F)(pF:∀z,0<F z)(dG:Differentiable ℝ G)(pG:∀z,0<G z):
    V0903TimeScoreCoordinates.mark (RelativeDeBruijn.logRatio F G) (ContinuousLinearMap.inl ℝ X X)=
      V0903ClockShearVector.spatial F-V0903ClockShearVector.spatial G:=by
  funext z
  apply ext_inner_right ℝ;intro v
  change inner ℝ (V0903TimeScoreCoordinates.mark _ _ z) v=
    inner ℝ (V0903ClockShearVector.spatial F z-V0903ClockShearVector.spatial G z) v
  rw [V0903TimeScoreCoordinates.mark_apply,inner_sub_left,V0903ClockShearVector.test,V0903ClockShearVector.test]
  have d:fderiv ℝ (RelativeDeBruijn.logRatio F G) z=
      fderiv ℝ (Real.log ∘ F) z-fderiv ℝ (Real.log ∘ G) z:=
    (((dF.log (fun w=>(pF w).ne')) z).hasFDerivAt.sub ((dG.log (fun w=>(pG w).ne')) z).hasFDerivAt).fderiv
  rw [d]
  rfl

/-- The retained *relative* vector of the shear entropy pairing equals
the same pre-refresh physical mark, for any actual smooth version of
the observed density. In particular no smooth-density version chosen
in the time calculation has to coincide definitionally with the frame
used to name the physical mark. -/
theorem projected (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b)(ξ:ℝ){p:ℝ}(hp:0<p)
    (V:X→ℝ)(dV:Differentiable ℝ V)(g G:S→ℝ)(dg:Differentiable ℝ g)(pg:∀z,0<g z)
    (dG:Differentiable ℝ G)(pG:∀z,0<G z)(H:X→ℝ)(pH:∀z,0<H z)
    (factor:∀x z,G (x,z)=H z*Real.exp (-V x)):
    let ν:=VisitObservedPhaseWhite.momentumObservedLaw (ComparisonMomentStep.noisyPhase Q b ξ)
      (precisionGain p) (√(1-(precisionGain p)^2))
    ν=((volume:Measure X).prod volume).withDensity (fun z=>ENNReal.ofReal (g z)) →
    V0903ClockShearVector.spatial g-V0903ClockShearVector.spatial G=ᵐ[ν] mark Q b ξ p V:=by
  intro ν law
  have same:V0903ClockShearVector.spatial g-V0903ClockShearVector.spatial G=position g V:=by
    funext z
    apply ext_inner_right ℝ;intro q
    change inner ℝ (V0903ClockShearVector.spatial g z-V0903ClockShearVector.spatial G z) q=
      inner ℝ (V0903ClockShearVector.spatial g z+gradient V z.1) q
    rw [inner_sub_left,inner_add_left,V0903ClockShearVector.test G,inner_gradient_left,
      V0903ClockShearScoreRegression.reference G dG pG V dV H pH factor z.1 q z.2,sub_neg_eq_add]
  rw [same]
  exact V0808SharpPositionDensity.identifies Q hb ξ hp V g dg pg law

end
end ColdStartV13.V0903ClockShearScore
#assert_standard_axioms ColdStartV13.V0903ClockShearScore.actual

#assert_standard_axioms ColdStartV13.V0903ClockShearScore.projected

#assert_standard_axioms ColdStartV13.V0903ClockShearScore.time_mark
