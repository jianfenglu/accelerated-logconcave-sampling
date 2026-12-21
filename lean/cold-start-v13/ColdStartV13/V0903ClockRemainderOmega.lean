import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.V0903ClockRemainderNativeBill

/-! The same fixed-length observed Haar density on which the transverse
score and the transported clock matrix are conditioned is exactly the
pushforward in the wide all-node Ω coupon. No measurable choice of a
smooth likelihood as a function of precision is needed. -/
namespace ColdStartV13.V0903ClockRemainderOmega
open Set MeasureTheory ProbabilityTheory Real
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take observed measurable_take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitSparePhysical (precisionGain)
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open RelativeDeBruijn (densityLaw)
open V0903ClockRemainderJacobian (matrix)
open scoped ENNReal
noncomputable section
variable {grid H h d:ℕ}
local notation "X" => Space d
local notation "S" => State d (M grid h)

/-- Arbitrary nonnegative measurable tests include the physical D1 and D2
payoffs as well as the E and R energies. -/
theorem payoff (Λ:Measure (X×X))[IsProbabilityMeasure Λ](hg:1≤grid)(ζ:Reduction grid H)(eq:H=h+1)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀y,0<k y)
    (lk:(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (C:S≃S)(hc:ContDiff ℝ 3 C)(hi:ContDiff ℝ 3 C.symm)(G:S→ℝ≥0∞)(mG:Measurable G):
    let b:=column (eq ▸ ζ : Reduction grid (h+1)) s p
    (∫⁻y,G y ∂densityLaw (vol d (M grid h)) (obs C (raw k b)))=
      ∫⁻w,G (C (take eq w)) ∂wide Λ ζ s p:=by
  intro b
  have hD:=VisitStackAuxiliaryFixedLengthDensity.actual Λ hg ζ eq hs hp k hk pk lk C hc hi
  rw [←hD.1]
  exact lintegral_map mG (hc.continuous.measurable.comp (measurable_take eq))

/-- The fixed-p part of J_s for the exact native transverse and matrix
marks is bounded by the literal U²+E²+W integrand in the full-tree bill. -/
theorem actual (D:Data d)(eq:D.H=h+1)(Λ:Measure (X×X))[IsProbabilityMeasure Λ](ζ:Reduction D.p D.H)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hp:10≤p)(k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀y,0<k y)
    (lk:(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (C₀ C:State d (M D.p h)≃State d (M D.p h))(ch:Differentiable ℝ C₀)
    (hc:ContDiff ℝ 3 C)(hi:ContDiff ℝ 3 C.symm)
    (shear:⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (J:X→ℝ)(v:Fin (M D.p h)→ℝ):
    let b:=column (eq ▸ ζ : Reduction D.p (h+1)) s p
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (M D.p h)) g
    let W:=fun y=>matrix C v y (observedMark k p b C y)
    let E:=V0903QuantitativeArray.E g J k p b C
    Measurable E → Measurable W →
    (∫⁻y,ENNReal.ofReal (‖E y‖^2) ∂ν)+(∫⁻y,ENNReal.ofReal (‖W y‖^2) ∂ν)≤
      V0903QuantitativeOmega.native D eq Λ ζ C₀ C J k s p v:=by
  intro b g ν W E mE mW
  let U:=fun y=>ENNReal.ofReal (‖E y‖^2)
  let R:=fun y=>ENNReal.ofReal (‖W y‖^2)
  have mU:Measurable U:=(mE.norm.pow_const 2).ennreal_ofReal
  have mR:Measurable R:=(mW.norm.pow_const 2).ennreal_ofReal
  have pos(x:State d (M D.p h)):C x=shearAmbient (p:=D.p) (h:=h) (1/2) (C₀ x):=congrFun shear x
  have arr(x:State d (M D.p h)):(C x).2=(C₀ x).2:=by rw [pos];rfl
  have w(x:State d (M D.p h)):R (C x)=cost C₀ v b k p (C₀ x):=
    (V0903ClockRemainderNativeBill.cost_eq C v b k p (C x)).trans
      (V0903ClockRemainderNativeBill.unchanged C C₀ (hc.differentiable (by norm_num)) ch arr v b k p x)
  change (∫⁻y,U y ∂ν)+(∫⁻y,R y ∂ν)≤_
  rw [←lintegral_add_left mU]
  have e:=payoff Λ D.p1 ζ eq hs hp k hk pk lk C hc hi (fun y=>U y+R y) (mU.add mR)
  refine e.le.trans ?_
  apply lintegral_mono
  intro x
  change U (C (take eq x)) + R (C (take eq x)) ≤ _
  rw [w (take eq x)]
  unfold U
  rw [pos (take eq x)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))) le_rfl

end
end ColdStartV13.V0903ClockRemainderOmega
#assert_standard_axioms ColdStartV13.V0903ClockRemainderOmega.payoff
#assert_standard_axioms ColdStartV13.V0903ClockRemainderOmega.actual
