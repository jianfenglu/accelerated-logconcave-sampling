import ColdStartV13.VisitGainTimeInitialFullChartPrice
import ColdStartV13.VisitRootMomentumThirdJet

/-! Every finite spatial order on the original initial chart, without
assuming extra smoothness of U. This is the same contracted physical
root solve; Gaussian-smoothed force has the required finite order. -/
namespace ColdStartV13.VisitGainTimeInitialAnySpatialChart
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ImplicitRowMap ColdStartV13.QuadratureFit ColdStartV13.Quadrature
open ColdStartV13.InitialRow ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.QuadratureFitTransfer ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.Precision
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.GainActualForwardClock
open ColdStartV13.ForceMixing ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open scoped ContDiff NNReal BigOperators
noncomputable section

section generic
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem solve_jets (A : I→I→ℝ) (s w : I→ℝ) (f : I→E→E) {a L : NNReal}
    {m : ℕ} (hm : 0<m) (hf : ∀ j,LipschitzWith a (f j))
    (hF : ∀ j,ContDiff ℝ (m:WithTop ℕ∞) (f j))
    (hA : ∀i,∑ j,|A i j|≤(L:ℝ)) (hB : ∀i,∑ j,|adjusted A s w i j|≤(L:ℝ)) (hc : a*L<1) :
    let e := momentumEquiv A s w f hf hA hB hc
    ContDiff ℝ (m:WithTop ℕ∞) (fun y : E×E=>e y.1 y.2) ∧
      ContDiff ℝ (m:WithTop ℕ∞) (fun y : E×E=>(e y.1).symm y.2) := by
  intro e
  have hm' : (m:WithTop ℕ∞)≠0 := by exact_mod_cast hm.ne'
  have hR : ContDiff ℝ (m:WithTop ℕ∞) (fun y : E×E=>right s y.1 y.2) :=
    contDiff_pi.mpr (fun i=>contDiff_fst.add (contDiff_snd.const_smul (s i)))
  have hL := solve_contDiff A f hf hF hm' hA hc
  have hB' := solve_contDiff _ f hf hF hm' hB hc
  have hW : ContDiff ℝ (m:WithTop ℕ∞) (weightRead w f) :=
    ContDiff.sum fun i _=>
      ((hF i).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I=>E) i).contDiff).const_smul _
  exact ⟨contDiff_snd.sub (hW.comp (hL.comp hR)),contDiff_snd.add (hW.comp (hB'.comp hR))⟩

end generic
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem root (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {m : ℕ} (hm : 0<m)
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z) :
    ContDiff ℝ (m:WithTop ℕ∞) (fun y : X×X=>D y.1 y.2) ∧
      ContDiff ℝ (m:WithTop ℕ∞) (fun y : X×X=>(D y.1).symm y.2) := by
  let F := C.frame
  let f := fun j : Clock C.p=>F.force (rootRadius C.p j)
  let w := primitiveWeight C.p C.p1 (2*t)
  have h0 : 90≤C.A := by have := C.hA;omega
  have hForce (r : ℝ) : F.force r=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r := by
    unfold F Data.frame posteriorFrame scheduledFrame
    generalize scheduled_row_inputs h0 C.k16 (show C.k=2^C.s from rfl) C.cut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hF (j : Clock C.p) : ContDiff ℝ (m:WithTop ℕ∞) (f j) := by
    dsimp only [f]
    rw [hForce]
    exact ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode _
      (rootRadius_bounds C.p j).1 m
  have hb : (F.rootBound:ℝ)=rowBound C.p C.q := by
    unfold F Data.frame posteriorFrame scheduledFrame
    generalize scheduled_row_inputs h0 C.k16 (show C.k=2^C.s from rfl) C.cut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  have vT : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hrow (i : Clock C.p) : ∑j,|adjusted (rootMatrix C.p) (clockTime C.p) w i j|≤(F.rootBound:ℝ) := by
    rw [hb]
    exact root_adjusted_row C.p1 F.q_pos (by nlinarith [F.q_ceil,sq_nonneg (C.q-1)]) _ vT i
  let E := momentumEquiv (rootMatrix C.p) (clockTime C.p) w f F.root_force_lip F.root_row hrow F.root_contract
  have hE : D=E := by
    funext x
    apply Equiv.ext
    intro z
    rw [hD]
    rw [←initial_is_b C.frame C.p1 t x z]
    rfl
  rw [hE]
  exact solve_jets _ _ _ _ hm F.root_force_lip hF F.root_row hrow F.root_contract

theorem full (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {m : ℕ} (hm : 0<m)
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (e : S≃S) (he : ∀z,e z=chartT C.frame C.p1 R (t,z)) :
    ContDiff ℝ (m:WithTop ℕ∞) e ∧ ContDiff ℝ (m:WithTop ℕ∞) e.symm := by
  obtain ⟨D,hD,_⟩ := VisitGainTimeInitialSideMultiplier.actual C ht
  obtain ⟨hS,hI⟩ := root C ht hm D hD
  have eo : e=rowEquiv R hR D := by
    apply Equiv.ext
    intro z
    rw [he]
    change replaceRow R (fun x a=>initialMomentumAt C.frame C.p1 ((2*t,x),a)) z=
      replaceRow R (fun x a=>D x a) z
    congr 1
    funext x a
    exact (initial_is_b C.frame C.p1 t x a).trans (hD x a).symm
  rw [eo]
  have H : ContDiff ℝ (m:WithTop ℕ∞) (fun z : S=>R.adjoint z.2) := R.adjoint.contDiff.comp contDiff_snd
  have hP := contDiff_fst.prodMk H
  exact ⟨contDiff_fst.prodMk (contDiff_snd.add (R.contDiff.comp ((hS.comp hP).sub H))),
    contDiff_fst.prodMk (contDiff_snd.add (R.contDiff.comp ((hI.comp hP).sub H)))⟩

#print axioms solve_jets
#print axioms root
#print axioms full
end
end ColdStartV13.VisitGainTimeInitialAnySpatialChart
