import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryBPShearDensity
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
import ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable
import ColdStartV13.VisitStackAuxiliaryBPSelectedSpatial
import ColdStartV13.VisitStackAuxiliaryBPAmbientScore
import ColdStartV13.VisitNativeArrayAffineScore

/-! Exact full-Hilbert lag and position payoff on the same physical star
chart as the fixed-position gain estimate. -/
namespace ColdStartV13.V0808GainStarPreshearPayoff
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead VisitComplementDensity
open VisitStackAuxiliaryFullLabels (M slot)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open VisitStackAuxiliaryBPAmbientScore (rel derivative)
open VisitStackAuxiliaryBPZeroPairRatio (heat_reference)
open VisitStackScheduledReference (heat_eq)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw raw_jets)
open VisitNativeArrayBilinear (G array_covector)
open VisitActualAngularMixed (Z)
open VisitGainNativeSpare (momentum)
open VisitNativeTranslatedReference (ref)
open GaussianConvolution (smoothedPotential)
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "t₀" => (1/2:ℝ)

def starCoeff (p h : ℕ) (i : Fin (M p h)) : ℝ :=
  if i=slot (p:=p) (h:=h) none then t₀ else 0

theorem mass (p h : ℕ) : ∑ i,(starCoeff p h i)^2 = t₀^2 := by
  unfold starCoeff
  rw [Finset.sum_eq_single (slot (p:=p) (h:=h) none)]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem adjoint (y : S) :
    (lift (d:=d) (starCoeff p h)).adjoint y.2 =
      t₀ • peek (slot (p:=p) (h:=h) none) y := by
  ext j
  simp only [adjoint_apply_coord,starCoeff,PiLp.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (slot (p:=p) (h:=h) none)]
  · simp; rfl
  · intro i _ hi
    simp [hi]
  · simp

/-- The translated reference matches the thermal chart after the literal
shear, and the likelihood quotient agrees pointwise on the preshear. -/
theorem likelihood (μ : Measure X) [IsProbabilityMeasure μ]
    (E₀ : B p h d ≃ B p h d)
    (hE : ContDiff ℝ 3 (native E₀)) (hI : ContDiff ℝ 3 (native E₀).symm)
    (hE₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack t₀))))
    (hI₁ : ContDiff ℝ 3 (native (E₀.trans (shearPack t₀))).symm)
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hp : ∀y,0<f y)
    (c : Fin (M p h)→ℝ) (hc : c=starCoeff p h) :
    let J₁ := smoothedPotential μ (Real.sqrt (1-t₀^2))
    let v := 1-∑ i,(c i)^2
    (rel (obs (native (E₀.trans (shearPack t₀))) f) J₁) ∘
        shearAmbient (p:=p) (h:=h) t₀ =
      fun y=>Real.log (obs (native E₀) f y / ref μ v (lift c).adjoint y) := by
  intro J₁ v
  funext y
  have hv : v=1-t₀^2 := by dsimp only [v]; rw [hc,mass]
  have hr : 0<Real.sqrt (1-t₀^2) := Real.sqrt_pos.2 (by norm_num)
  have hvR : (Real.sqrt (1-t₀^2))^2=v := by
    rw [Real.sq_sqrt (by norm_num),hv]
  have hObs : 0<obs (native E₀) f y := by
    have hn := (VisitChartContinuity.det_inverse (C:=(native E₀).symm)
      (hI.differentiable (by norm_num)) (hE.differentiable (by norm_num)) y).1
    exact mul_pos (abs_pos.mpr hn) (hp _)
  have hRef : ref μ v (lift c).adjoint y =
      Real.exp (-J₁ (shearAmbient (p:=p) (h:=h) t₀ y).1)*stdDensity y.2 := by
    change HeatEquation.density μ v (y.1+(lift c).adjoint y.2)*stdDensity y.2 = _
    rw [hc,adjoint,←hvR,←heat_eq]
    exact congrArg (fun z : ℝ => z*stdDensity y.2)
      (heat_reference μ hr (y.1+(1/2:ℝ) • peek (slot (p:=p) (h:=h) none) y))
  change Real.log (obs (native (E₀.trans (shearPack t₀))) f (shearAmbient t₀ y))+
    J₁ (shearAmbient (p:=p) (h:=h) t₀ y).1-Real.log (stdDensity y.2)=_
  rw [VisitStackAuxiliaryBPShearDensity.actual E₀ t₀ f hf hp hE hI hE₁ hI₁,
    hRef,Real.log_div hObs.ne' (mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne',
    Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos _).ne',Real.log_exp]
  ring

def pos (F : S→ℝ) (y : S) : X :=
  (toDual ℝ X).symm ((fderiv ℝ F y).comp (inl ℝ X A))

theorem raw_covectors (J : X→ℝ) (hJ : Differentiable ℝ J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (b : Fin (M p h)→ℝ) (x : S) :
    let f := VisitStackAuxiliaryBPNativeRawCovector.rel J k b
    G f x=lift b (momentum k b x) ∧
      pos f x=VisitTerminalRoughSelectedFisher.score k J
        (VisitActualNativeMomentumEnergy.rawRead b x) := by
  intro f
  obtain ⟨hS,hP⟩ := raw_jets k hk hkP b
  constructor
  · apply ext_inner_right ℝ
    intro z
    rw [array_covector]
    change fderiv ℝ (rel (raw k b) J) x (0,z)=_
    rw [derivative (raw k b) hS hP J hJ,show ((0:X),z).1=0 from rfl,
      map_zero,add_zero,←array_covector,VisitNativeArrayAffineScore.raw_array k hk hkP,
      inner_sub_left,sub_add_cancel]
  · apply ext_inner_right ℝ
    intro z
    rw [pos,toDual_symm_apply]
    exact VisitStackAuxiliaryBPSelectedSpatial.actual J hJ k (hk.of_le (by norm_num)) hkP b x z

/-- Exact square, with the same original lower score and inverse
physical radius, not a bound on the different post-shear covector. -/
theorem square (J : X→ℝ) (hJ : Differentiable ℝ J)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    (b : Fin (M p h)→ℝ) (E : S≃S) (R : A≃L[ℝ]A) (F : S→ℝ) (y : S) :
    let f := VisitStackAuxiliaryBPNativeRawCovector.rel J k b
    let u := VisitTerminalRoughSelectedFisher.score k J
      (VisitActualNativeMomentumEnergy.rawRead b (E.symm y))
    VisitStackOriginalWeightedPayoffMeasurable.cost R
      (fun z=>fderiv ℝ F z-fderiv ℝ f (E.symm z)) y =
      ENNReal.ofReal (‖pos F y-u‖^2+‖R.symm (G F y-lift b (Z k b E y))‖^2) := by
  intro f u
  obtain ⟨ha,hx⟩ := raw_covectors J hJ k hk hkP b (E.symm y)
  let K := fderiv ℝ F y - fderiv ℝ f (E.symm y)
  have hA : (toDual ℝ A).symm (K.comp (inr ℝ X A)) = G F y-G f (E.symm y) := by
    apply ext_inner_right ℝ
    intro z
    rw [toDual_symm_apply,inner_sub_left,array_covector,array_covector]
    rfl
  have hX : (toDual ℝ X).symm (K.comp (inl ℝ X A)) = pos F y-pos f (E.symm y) := by
    apply ext_inner_right ℝ
    intro z
    rw [toDual_symm_apply,inner_sub_left,pos,pos,toDual_symm_apply,toDual_symm_apply]
    rfl
  change ENNReal.ofReal (‖(toDual ℝ X).symm (K.comp (inl ℝ X A))‖^2+
    ‖R.symm ((toDual ℝ A).symm (K.comp (inr ℝ X A)))‖^2)=_
  rw [hA,hX,ha,hx]
  rfl

end
end ColdStartV13.V0808GainStarPreshearPayoff
#assert_standard_axioms ColdStartV13.V0808GainStarPreshearPayoff.likelihood
#assert_standard_axioms ColdStartV13.V0808GainStarPreshearPayoff.square
#print axioms ColdStartV13.V0808GainStarPreshearPayoff.square
