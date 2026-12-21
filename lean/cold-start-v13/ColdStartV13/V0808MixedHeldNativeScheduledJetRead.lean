import ColdStartV13.V0808MixedHeldNativeOUPositionDerivative
import ColdStartV13.V0808InitialPositionSelectedChart
import ColdStartV13.V0808InitialHeldScheduledGeometry
import ColdStartV13.VisitSpareTranslation
import Mathlib.Analysis.Normed.Group.Bounded

/-! The exact high chart position jet on the real retained array.
Inserting only the true spare translates the same original inverse
and leaves its position derivative and Jacobian unchanged. The
remaining raw x-jet is the literal product rule on the original chart. -/
namespace ColdStartV13.V0808MixedHeldNativeScheduledJetRead
open Set MeasureTheory ContinuousLinearMap
open scoped Topology
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitSpareTranslation (inverse_atom derivative_invariant)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative (positionJet)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Y" => State d n

def insertSpare (j : Fin n) (a : A) (x o : X) : Y := (x,a)+atom j o

def inverseRow (E : Y≃Y) (a : A) (x : X) : Y := E.symm (x,a)

def inverseFilled (E : Y≃Y) (j : Fin n) (a : A) (o x : X) : Y :=
  E.symm (insertSpare j a x o)

def jac (E : Y≃Y) (a : A) (x : X) : ℝ := |(fderiv ℝ E.symm (x,a)).det|

theorem inverse_read (E : Y≃Y) (hI : Differentiable ℝ E.symm)
    (j : Fin n) (ht : ∀y o,E (y+atom j o)=E y+atom j o)
    (a : A) (x o : X) :
    inverseFilled E j a o x=inverseRow E a x+atom j o ∧
      fderiv ℝ (inverseFilled E j a o) x=fderiv ℝ (inverseRow E a) x ∧
      |(fderiv ℝ E.symm (insertSpare j a x o)).det|=jac E a x := by
  have hShift (z : Y) : E.symm (z+atom j o)=E.symm z+atom j o :=
    inverse_atom E (atom j o) (fun y=>ht y o) z
  have hFun : inverseFilled E j a o=fun u=>inverseRow E a u+atom j o :=
    funext fun u=>hShift (u,a)
  have hPair : Differentiable ℝ (fun u : X=>(u,a)) :=
    differentiable_id.prodMk (differentiable_const a)
  have hRow : Differentiable ℝ (inverseRow E a) := hI.comp hPair
  refine ⟨hShift (x,a),?_,?_⟩
  · rw [hFun]
    exact ((hRow x).hasFDerivAt.add_const (atom j o)).fderiv
  · exact congrArg (fun B : Y→L[ℝ]Y=>|B.det|)
      (derivative_invariant E.symm hI (atom j o) hShift (x,a))

theorem inverse_bound (E : Y≃Y) (hI : ContDiff ℝ 2 E.symm)
    (j : Fin n) (ht : ∀y o,E (y+atom j o)=E y+atom j o)
    (a : A) (x₀ : X) :
    ∃ B : ℝ,0≤B ∧ ∀x∈Metric.closedBall x₀ 1,∀o : X,
      ‖inverseFilled E j a o x‖≤B+‖atom (d:=d) j‖*‖o‖ ∧
      ‖fderiv ℝ (inverseFilled E j a o) x‖≤B := by
  have hPair : ContDiff ℝ 2 (fun u : X=>(u,a)) := contDiff_id.prodMk contDiff_const
  have hRow : ContDiff ℝ 2 (inverseRow E a) := hI.comp hPair
  have hDer := (hRow.fderiv_right (m:=1) (by norm_num)).continuous
  have hBall := isCompact_closedBall x₀ 1
  obtain ⟨B₁,h₁⟩ := hBall.exists_bound_of_continuousOn hRow.continuous.continuousOn
  obtain ⟨B₂,h₂⟩ := hBall.exists_bound_of_continuousOn hDer.continuousOn
  let B := max 0 (max B₁ B₂)
  refine ⟨B,le_max_left _ _,?_⟩
  intro x hx o
  obtain ⟨hR,hD,_⟩ := inverse_read E (hI.differentiable (by norm_num)) j ht a x o
  refine ⟨?_,?_⟩
  · rw [hR]
    exact (norm_add_le _ _).trans (add_le_add
      ((h₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))) ((atom j).le_opNorm _))
  · rw [hD]
    exact (h₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem raw_jet (E : Y≃Y) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (j : Fin n) (ht : ∀y o,E (y+atom j o)=E y+atom j o)
    (f : Y→ℝ) (hf : Differentiable ℝ f) (a : A) (x o : X) :
    let F := fun z : X×X=>obs E f (insertSpare j a z.1 z.2)
    let p := inverseFilled E j a o x
    positionJet F x o=
      jac E a x • ((fderiv ℝ f p).comp (fderiv ℝ (inverseRow E a) x))+
        f p • fderiv ℝ (jac E a) x := by
  intro F p
  let J := fun z : Y=>|(fderiv ℝ E.symm z).det|
  have hJ : ContDiff ℝ 2 J := by
    let : (vol d n).IsAddHaarMeasure := by unfold vol;infer_instance
    simpa only [J,mul_one] using (positive_C2_density_of_chart (vol d n) E hE hI
      (fun _=>1) contDiff_const (fun _=>zero_lt_one)).2.1
  have hPair : ContDiff ℝ 2 (fun u : X=>(u,a)) := contDiff_id.prodMk contDiff_const
  have hJa : ContDiff ℝ 2 (jac E a) := hJ.comp hPair
  let P := inverseFilled E j a o
  have hP : Differentiable ℝ P := (hI.differentiable (by norm_num)).comp
    ((differentiable_id.prodMk (differentiable_const a)).add (differentiable_const (atom j o)))
  have hEq : (fun u : X=>F (u,o))=(fun u=>jac E a u*f (P u)) := by
    funext u
    change |(fderiv ℝ E.symm (insertSpare j a u o)).det| * f (P u)=_
    rw [(inverse_read E (hI.differentiable (by norm_num)) j ht a u o).2.2]
  have hp : HasFDerivAt (fun u : X=>f (P u))
      ((fderiv ℝ f p).comp (fderiv ℝ (inverseRow E a) x)) x := by
    rw [←(inverse_read E (hI.differentiable (by norm_num)) j ht a x o).2.1]
    exact (hf p).hasFDerivAt.comp x (hP x).hasFDerivAt
  unfold positionJet
  rw [hEq]
  exact ((hJa.differentiable (by norm_num) x).hasFDerivAt.mul hp).fderiv

/-- Literal scheduled initial momentum chart, with the original root
and a distinct original spare. No new smooth chart or score is chosen. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (i j : Fin n) (hij : i≠j)
    (E : Y≃Y) (he : ∀y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y)
    (f : Y→ℝ) (hf : Differentiable ℝ f) (a : A) (x o : X) :
    let F := fun z : X×X=>obs E f (insertSpare j a z.1 z.2)
    let p := inverseFilled E j a o x
    positionJet F x o=
      jac E a x • ((fderiv ℝ f p).comp (fderiv ℝ (inverseRow E a) x))+
        f p • fderiv ℝ (jac E a) x := by
  intro F p
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  have hS := (V0808InitialPhysicalSpareFixed.actual i j hij _ E he).2
  exact raw_jet E hE hI j hS f hf a x o

end
end ColdStartV13.V0808MixedHeldNativeScheduledJetRead
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeScheduledJetRead.inverse_bound
#print axioms ColdStartV13.V0808MixedHeldNativeScheduledJetRead.inverse_bound
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeScheduledJetRead.actual
#print axioms ColdStartV13.V0808MixedHeldNativeScheduledJetRead.actual
