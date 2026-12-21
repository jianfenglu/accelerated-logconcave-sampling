import ColdStartV13.VisitEdropLocalLagGeometry
import ColdStartV13.VisitImpulseNativeRawRate
import ColdStartV13.VisitImpulseNativeCutoffCurrent
import ColdStartV13.VisitCoefficientAllClockRows

namespace ColdStartV13.VisitEdropLocalDeltaGeometry
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitEdropLocalLagGeometry
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "P" => ℝ×X
local notation "J" => B→L[ℝ]B

def projection (b : Bool) : B→L[ℝ]X :=
  if b then ContinuousLinearMap.snd ℝ X X else ContinuousLinearMap.fst ℝ X X

theorem clock_eq (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (t : ℝ) (x : X) (w : B) (b : Bool) :
    VisitFreshFittedClock.clock b false C.frame hr hr₁ x t w=
      projection b (phi0 C.frame hr hr₁ t (x,w)) := by
  have h := VisitCoefficientAllClockRows.native_eq C.frame hr hr₁ x t false b false w
  cases b <;> simpa [VisitCoefficientAllClockRows.native,VisitCoefficientAllClockRows.datum,
    VisitCoefficientAllClockRows.coeff,projection,phi0_eq] using h

def trueDot (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (v : P×B) : B :=
  VisitImpulseNativeRawRate.W C hr hr₁ (clock v.1.1) v.1.2 v.2

theorem trueDot_measurable (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Measurable (trueDot C hr hr₁) := by
  let A := fun i (z : X×B)=>injections C.frame hr hr₁ i z.1 z.2
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled_force_two C t ht).of_le (by norm_num)
  have hA (i : Bool×Cube C.p) : Continuous (A i) := by
    obtain ⟨b,k⟩ := i
    have h := (actualForce_contDiff C.frame hr hr₁ hF one_ne_zero k).continuous
    cases b
    · exact h.prodMk continuous_const
    · exact continuous_const.prodMk h
  have ht : Measurable (fun v : P×B=>(clock v.1.1 : ℝ)) :=
    measurable_const.max (measurable_const.min measurable_fst.fst)
  have hw (k : Bool×Cube C.p) : Measurable (fun t=>rates C.p C.q C.L r t k) := by
    have he : (fun t=>rates C.p C.q C.L r t k)=
        deriv (fun t=>weights C.p C.q C.L r t k) :=
      funext (fun t=>(weight_deriv t k).deriv.symm)
    rw [he]
    exact measurable_deriv _
  change Measurable (fun v : P×B=>∑ i,rates C.p C.q C.L r (clock v.1.1) i • A i (v.1.2,v.2))
  exact Finset.measurable_fun_sum _ (fun i _=>
    ((hw i).comp ht).smul ((hA i).measurable.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem time_read (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (v : P×B) (b : Bool) :
    deriv (fun t=>VisitFreshFittedClock.clock b false C.frame hr hr₁ v.1.2 t v.2)
      (clock v.1.1) = projection b (trueDot C hr hr₁ v) := by
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled_force_two C t ht).of_le (by norm_num)
  have hh := (native_DCT_pair C.frame hr hr₁ v.1.2 v.2 (clock v.1.1) hF).1
  have he : (fun t=>VisitFreshFittedClock.clock b false C.frame hr hr₁ v.1.2 t v.2)=
      fun t=>projection b (phi0 C.frame hr hr₁ t (v.1.2,v.2)) :=
    funext (fun t=>clock_eq C hr hr₁ t v.1.2 v.2 b)
  rw [he]
  exact ((projection b).hasFDerivAt.comp_hasDerivAt _ hh).deriv

theorem space_read (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (v : P×B) (b : Bool) :
    fderiv ℝ (VisitFreshFittedClock.clock b false C.frame hr hr₁ v.1.2 (clock v.1.1)) v.2 =
      (projection b).comp (jacobian C hr hr₁ v) := by
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled_force_two C t ht).of_le (by norm_num)
  have he : VisitFreshFittedClock.clock b false C.frame hr hr₁ v.1.2 (clock v.1.1)=
      fun w=>projection b (phi C hr hr₁ v.1 w) :=
    funext (fun w=>clock_eq C hr hr₁ (clock v.1.1) v.1.2 w b)
  have h := contDiff_snd.sub (correction_contDiff C.frame hr hr₁ (clock v.1.1) hF one_ne_zero)
  have hd : Differentiable ℝ (phi C hr hr₁ v.1) :=
    (h.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  rw [he]
  exact ((projection b).hasFDerivAt.comp v.2 (hd v.2).hasFDerivAt).fderiv

def current (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (z : (X×B)×X) : B :=
  velocity C z.1.1 hr hr₁ z.1.2-skewScore C hr hr₁ z.1.1 z.1.2 z.2

theorem current_continuous (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (current C hr hr₁) := by
  let Q := fun z : (X×B)×X=>(z.1.1,z.1.2.1)
  let M := fun w : X×X=>matV C w.1 hr hr₁ w.2
  have hQ : Continuous Q := continuous_fst.fst.prodMk continuous_fst.snd.fst
  have hM : Continuous M := (VisitImpulseJointMatrix.smooth C hr hr₁).continuous
  have h₁ : Continuous (fun z : (X×B)×X=>velocity C z.1.1 hr hr₁ z.1.2) :=
    (VisitImpulseNativeCutoffCurrent.canonical_cont C hr hr₁).comp continuous_fst
  have h₂ : Continuous (fun z : (X×B)×X=>skewScore C hr hr₁ z.1.1 z.1.2 z.2) :=
    ((((hM.comp hQ).clm_apply continuous_snd).const_smul (1/2:ℝ)).prodMk continuous_const)
  exact h₁.sub h₂

/-- The exact local zero-gain paired velocity with nonzero raw score
is jointly Borel on the unchanged original centre and old W/G pair. -/
def delta (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (v : (P×B)×X) : B :=
  trueDot C hr hr₁ v.1-jacobian C hr hr₁ v.1 (current C hr hr₁ ((v.1.1.2,v.1.2),v.2))

theorem delta_measurable (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Measurable (delta C hr hr₁) := by
  let R := fun v : (P×B)×X=>((v.1.1.2,v.1.2),v.2)
  have hR : Continuous R := (continuous_fst.fst.snd.prodMk continuous_fst.snd).prodMk continuous_snd
  have hA : Continuous (fun v : J×B=>v.1 v.2) := continuous_fst.clm_apply continuous_snd
  exact ((trueDot_measurable C hr hr₁).comp measurable_fst).sub
    (hA.measurable.comp (((joint C hr hr₁).2.measurable.comp measurable_fst).prodMk
      ((current_continuous C hr hr₁).comp hR).measurable))

end
end ColdStartV13.VisitEdropLocalDeltaGeometry
#print axioms ColdStartV13.VisitEdropLocalDeltaGeometry.clock_eq
#print axioms ColdStartV13.VisitEdropLocalDeltaGeometry.trueDot_measurable
#print axioms ColdStartV13.VisitEdropLocalDeltaGeometry.time_read
#print axioms ColdStartV13.VisitEdropLocalDeltaGeometry.space_read
#print axioms ColdStartV13.VisitEdropLocalDeltaGeometry.delta_measurable
