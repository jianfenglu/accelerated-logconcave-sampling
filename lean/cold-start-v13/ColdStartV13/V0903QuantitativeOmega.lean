import ColdStartV13.V0903QuantitativeArray
import ColdStartV13.VisitStackOriginalFullArrayRegularOmegaAndTailSelected
import ColdStartV13.VisitBracketProbability
import ColdStartV13.VisitCoefficientIntegratedTable

namespace ColdStartV13.V0903QuantitativeOmega
open MeasureTheory Set ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitSparePhysical (precisionGain)
open VisitTerminalActualUpperLaw (pack unpack)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take observed measurable_take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitTerminalRoughSelectedFisher (score)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open VisitActualNativeMomentumEnergy (rawRead rawRead_meas)
open VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost costs)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open GibbsCurvature
open GaussianConvolution (smoothedPotential)
open RelativeDeBruijn (densityLaw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ContDiff Gradient
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- U²+E²+W² on the original selected observation, at one s,p.
No energy at another precision or unrelated selected path occurs. -/
def native (D : Data d) (H : D.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction D.p D.H) (C₀ C : State d (M D.p h)≃State d (M D.p h))
    (J : X→ℝ) (k : Joint X→ℝ) (s p : ℝ) (v : Fin (M D.p h)→ℝ) :=
  let b := column (H ▸ ζ : Reduction D.p (h+1)) s p
  let g := obs C (raw k b)
  let W := VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ v b k p
  ∫⁻ w, (let y := C₀ (take H w)
         let z := shearAmbient (p:=D.p) (h:=h) (1/2) y
         ENNReal.ofReal (‖VisitStackAuxiliaryBPObservedMarks.U (g ∘ unpack) J (pack z)‖^2+
           ‖V0903QuantitativeArray.E g J k p b C z‖^2)+W y) ∂wide Λ ζ s p

/-- The source's two stock array payoffs, unchanged in integrand and
measure. Residual error rows remain in the common nonnegative bill. -/
def stock (D : Data d) (H : D.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction D.p D.H) (C₀ C : State d (M D.p h)≃State d (M D.p h))
    (J₀ J₁ : X→ℝ) (k : Joint X→ℝ) (s p : ℝ) (v : Fin (M D.p h)→ℝ) :=
  let b := column (H ▸ ζ : Reduction D.p (h+1)) s p
  let g := obs C (raw k b)
  let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
  let F := VisitStackAuxiliaryBPAmbientScore.rel g J₁ ∘ shearAmbient (p:=D.p) (h:=h) (1/2)
  let r := physicalRadius D.q (p:=D.p) (h:=h)
  let R := VisitPhysicalDiagonalMark.scale (d:=d) r (fun j=>(bounds D.frame j).1.ne')
  let L := VisitStackOriginalWeightedPayoffMeasurable.cost R (fun y=>fderiv ℝ F y-fderiv ℝ f (C₀.symm y))
  let W := VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ v b k p
  measureCost D H (1/2) (oneClock D) Λ ζ C₀ s p L W

theorem fixed (D : Data d) (H : D.H=h+1) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction D.p D.H) (C₀ C : State d (M D.p h)≃State d (M D.p h))
    (hc : ⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm) (h₀ : Continuous C₀) (hi : Continuous C₀.symm)
    (J₀ J₁ : X→ℝ) (hd₀ : Differentiable ℝ J₀) (hd₁ : Differentiable ℝ J₁) {B : NNReal}
    (hJ : LipschitzWith B (gradient J₀)) (P k : Joint X→ℝ) (cP : Continuous P) (pP : ∀z,0≤P z)
    (hk : ContDiff ℝ 2 k) (pk : ∀z,0<k z) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (v : Fin (M D.p h)→ℝ) (hg : 1≤D.p) :
    let Λ := phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let β := precisionGain p
    let μ := momentumObservedLaw Λ β (√(1-β^2))
    Λ.map (WithLp.toLp 2)=densityLaw volume P →
    μ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    native D H Λ ζ C₀ C J₁ k s p v ≤ 4*(stock D H Λ ζ C₀ C J₀ J₁ k s p v+
      ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))) := by
  intro Λ _ β μ lP lk
  have hb := precisionGain_bounds hp
  have hscore := VisitTerminalRoughSelectedFisher.selected D.frame h hξ hist step hb.1.le
    (by nlinarith [hb.1,hb.2.2]) J₀ hJ P k cP pP hk pk lP lk
  let b := column (H ▸ ζ : Reduction D.p (h+1)) s p
  let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
  let g := obs C (raw k b)
  let F := VisitStackAuxiliaryBPAmbientScore.rel g J₁ ∘ shearAmbient (p:=D.p) (h:=h) (1/2)
  let r := physicalRadius D.q (p:=D.p) (h:=h)
  let R := VisitPhysicalDiagonalMark.scale (d:=d) r (fun j=>(bounds D.frame j).1.ne')
  let L := VisitStackOriginalWeightedPayoffMeasurable.cost R (fun y=>fderiv ℝ F y-fderiv ℝ f (C₀.symm y))
  let W := VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ v b k p
  let Z := wide Λ ζ s p
  let T := ⇑C₀ ∘ take (grid:=D.p) (d:=d) H
  let X₀ := rawRead b ∘ C₀.symm
  let u := fun w : X×X=>ENNReal.ofReal (‖score k J₀ w‖^2)
  have mT : Measurable T := h₀.measurable.comp (measurable_take H)
  have mX : Measurable X₀ := (rawRead_meas b).comp hi.measurable
  have law : Z.map (X₀ ∘ T)=μ := by
    rw [←Measure.map_map mX mT]
    exact VisitStackAuxiliaryFixedLengthMomentumEnergy.read Λ hg ζ H hs hp C₀ h₀ hi
  let : IsProbabilityMeasure μ := by
    have mo : Measurable (VisitObservedPhaseWhite.observeMomentum (E:=X) β (√(1-β^2))) := by
      unfold VisitObservedPhaseWhite.observeMomentum
      fun_prop
    exact (Measure.isProbabilityMeasure_map_iff mo.aemeasurable).2 inferInstance
  have iu : Integrable (fun w=>‖score k J₀ w‖^2) μ := hscore.1.integrable_norm_pow' (p:=2)
  have mu : AEMeasurable u (Z.map (X₀ ∘ T)) := law ▸ iu.aemeasurable.ennreal_ofReal
  have meas : AEMeasurable (fun w=>u ((X₀ ∘ T) w)) Z :=
    mu.comp_aemeasurable (mX.comp mT).aemeasurable
  have hu : (∫⁻ w,u (X₀ (T w)) ∂Z)≤ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀)) := by
    change (∫⁻ w,u ((X₀ ∘ T) w) ∂Z)≤_
    rw [←lintegral_map' mu (mX.comp mT).aemeasurable,law]
    exact (ofReal_integral_eq_lintegral_ofReal iu (ae_of_all _ fun _=>sq_nonneg _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hscore.2)
  have hG := (VisitStackAuxiliaryFixedLengthDensity.actual Λ hg ζ H hs hp k hk pk lk C hC hI).2
  let other := fun w=>L (T w)+W (T w)+costs D H (1/2) (oneClock D) Λ ζ s p w
  calc
    _ ≤ ∫⁻ w,4*(other w+u ((X₀ ∘ T) w)) ∂Z := by
      apply lintegral_mono
      intro w
      have q := V0903QuantitativeArray.actual C₀ C hc g hG.1 hG.2 J₀ J₁ hd₀ hd₁ k hk pk p hb.1.ne' b r
        (fun j=>(bounds D.frame j).1.ne') (fun j=>⟨(bounds D.frame j).1.le,(bounds D.frame j).2⟩) (T w)
      apply (add_le_add q (le_refl (W (T w)))).trans
      change 4*(u ((X₀ ∘ T) w)+L (T w))+W (T w)≤4*(other w+u ((X₀ ∘ T) w))
      simp only [other,mul_add]
      have hw : W (T w)≤4*W (T w) := le_mul_of_one_le_left' (by norm_num)
      calc
        _ ≤ (4*u ((X₀ ∘ T) w)+4*L (T w))+(4*W (T w)+
           4*costs D H (1/2) (oneClock D) Λ ζ s p w) := add_le_add le_rfl (hw.trans le_self_add)
        _ = _ := by ac_rfl
    _ = 4*(stock D H Λ ζ C₀ C J₀ J₁ k s p v+∫⁻ w,u ((X₀ ∘ T) w) ∂Z) := by
      rw [lintegral_const_mul' _ _ (by norm_num)]
      exact congrArg (fun x:ENNReal=>4*x) (lintegral_add_right' other meas)
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl hu)

/-- Ω integration on the literal bounded precision law and subprobability
length law. The selected k need not even be chosen continuously in p. -/
theorem average {d step : ℕ} {L : ℝ} (hL : 1≤L) (J T : ℝ→ℝ→ℝ≥0∞) (I : ℝ≥0∞)
    (h : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→J s p≤4*(T s p+I)) :
    (∫⁻ s,∫⁻ p,J s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step) ≤
    4*((∫⁻ s,∫⁻ p,T s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step)+I) := by
  let _ : IsProbabilityMeasure (bracketMeasure L) := VisitBracketProbability.bracket_probability hL
  apply ClockSurvivalTablePrice.omega_row_price _ _ _ _ _ _ (by norm_num)
  filter_upwards [VisitCoefficientIntegratedTable.support d step] with s hs
  calc
    _ ≤ ∫⁻ p,4*(T s (max 10 p)+I) ∂bracketMeasure L := lintegral_mono (fun p=>h s hs _ (le_max_left _ _))
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
end
end ColdStartV13.V0903QuantitativeOmega
#assert_standard_axioms ColdStartV13.V0903QuantitativeOmega.fixed
#assert_standard_axioms ColdStartV13.V0903QuantitativeOmega.average
