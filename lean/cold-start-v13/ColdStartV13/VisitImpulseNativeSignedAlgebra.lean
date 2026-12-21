import ColdStartV13.VisitImpulseNativeCutoffPort
import ColdStartV13.VisitImpulseNativeRawRate
import ColdStartV13.VisitImpulseNativeDeltaPhi
import ColdStartV13.VisitImpulseFullArrayCurrent

namespace ColdStartV13.VisitImpulseNativeSignedAlgebra
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.VisitImpulseCompactLagMeas ColdStartV13.VisitImpulseNativeFullLog
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulseNativeDeltaCurrent
open ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulseNativeRawRate
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitImpulseClockWeightedSkew
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def skewPair (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : X) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (μ : Measure X) (β : ℝ) (ζ : Reduction C.p C.H) (s : ℝ) (y : Tape C) : B :=
  let α := center C.frame x i l y
  let w := pair j y
  let e := full β (retained C.p C.H ζ s)
  let k := (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  VisitCoefficientZeroSkewOrbit.velocity C α hr hr₁ w-skewScore C hr hr₁ α w k

/-- The physical no-spare log cutoff uses the very same full weighted
skew as the actual Gaussian-plus-score current, supported on W/G. -/
theorem lifted_skew (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : β^2<1) (ζ : Reduction C.p C.H) (s : ℝ) (y : Tape C) :
    let l := List.ofFn a.2
    let j := nodeSlot C i a
    let U := arrayV μ β (full β (retained C.p C.H ζ s))
    velocity (VisitImpulseFullArrayCurrent.basis C j) U
      (VisitImpulseFullArrayCurrent.field C hr hr₁ x i.val l j) y =
        putPair j (skewPair C hr hr₁ x i.val l j μ β ζ s y) := by
  intro l j U
  have he : localRetained ζ j s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  have h := VisitImpulseFullArrayCurrent.weighted C hr hr₁ x i.val l j (slot_at C i a) μ hβ ζ s y
  dsimp only at h
  rw [he] at h
  rw [VisitImpulseNativeDeltaFibre.put_eq]
  exact h

/-- Signed—not an absolute-value substitute—payoff of the actual
V minus its divergence-free skew. Both sides are evaluated on the
same original y and finite-p auxiliary input. -/
theorem payoff (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) (hu : (u i a:ℝ)∈Ioo (0:ℝ) 1) (y : Tape C) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let t := u i a
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let U := arrayV μ β e
    let φ := test C hr.1 hr.2 t x i.val l j U
    let V := v C hr.1 hr.2 t x i.val l j
    let S := skewPair C hr.1 hr.2 x i.val l j μ β ζ s
    let w := pair j y
    let Θ := fun z=>phi0 C.frame hr.1 hr.2 t (center C.frame x i.val l y,z)
    let P := pA μ β e j y
    let D := WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y)
    fderiv ℝ φ y (putPair j (V y-S y))=P D+hhatCLM Θ P w D := by
  intro l hr j t β e U φ V S w Θ P D
  let α := center C.frame x i.val l y
  let U₀ := U ∘ fibre j y
  let P₀ := fderiv ℝ Θ w
  let z₀ := (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  have hβ : β^2<1 := (physical_gain hp).2.2
  have hScore : fderiv ℝ U₀ w=referenceCovector w-(innerSL ℝ z₀).comp (ContinuousLinearMap.snd ℝ X X) := by
    have h := (VisitImpulseNativeDeltaFibre.pullback_score μ hβ e j y).fderiv
    change fderiv ℝ U₀ w=referenceCovector w-P at h
    have hpA : P=(innerSL ℝ z₀).comp (ContinuousLinearMap.snd ℝ X X) :=
      VisitImpulseNativeDeltaFibre.retained_pA μ β ζ j s y
    rwa [hpA] at h
  have hS : velocity pairBasis U₀ (K C hr.1 hr.2 α) w=S y :=
    VisitImpulseNativeDeltaCurrent.weighted C hr.1 hr.2 α w z₀ U₀ hScore
  have hW : deriv (fun τ=>phi0 C.frame hr.1 hr.2 τ (α,w)) t=W C hr.1 hr.2 t α w :=
    (native_DCT_pair C.frame hr.1 hr.2 α w t
      (fun τ hτ _=>(scheduled_force_two C τ hτ).of_le (by norm_num))).1.deriv
  have hd := VisitImpulseNativeDeltaPhi.native_field C u μ x i a ζ (s:=s) hp hu y
  change deriv (fun τ=>phi0 C.frame hr.1 hr.2 τ (α,w)) t-
    P₀ (velocity pairBasis U₀ (K C hr.1 hr.2 α) w)=D at hd
  rw [hS,hW] at hd
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr.1 hr.2 t
  obtain ⟨_,A,hA,_,_⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2 t
    hLip hk (fun τ hτ _=>scheduled_force_two C τ hτ) α w
  have hUnit : IsUnit P₀ := by
    change IsUnit (fderiv ℝ Θ w)
    rw [←hA]
    exact unit_fibre A
  obtain ⟨E,hE⟩ := hUnit
  have hV : P₀ (V y)=W C hr.1 hr.2 t α w := by
    change P₀ (Ring.inverse P₀ (W C hr.1 hr.2 t α w))=_
    rw [←hE,Ring.inverse_unit]
    change (((↑E : B→L[ℝ]B)*(↑(E⁻¹) : B→L[ℝ]B))) (W C hr.1 hr.2 t α w)=_
    rw [←Units.val_mul,mul_inv_cancel]
    rfl
  have hD : P₀ (V y-S y)=D := by rw [map_sub,hV,hd]
  have H := VisitImpulseNativeCutoffPort.along C u μ x i a ζ (s:=s) hp y (V y-S y)
  change fderiv ℝ φ y (putPair j (V y-S y))=P (P₀ (V y-S y))+hhatCLM Θ P w (P₀ (V y-S y)) at H
  rwa [hD] at H

end
end ColdStartV13.VisitImpulseNativeSignedAlgebra
#print axioms ColdStartV13.VisitImpulseNativeSignedAlgebra.lifted_skew
#print axioms ColdStartV13.VisitImpulseNativeSignedAlgebra.payoff
