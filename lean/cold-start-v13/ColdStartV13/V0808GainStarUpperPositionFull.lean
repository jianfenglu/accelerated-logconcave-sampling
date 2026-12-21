import ColdStartV13.V0808GainStarUpperPositionPrice
import ColdStartV13.V0808GainRawHighPosition
import ColdStartV13.V0808InitialSourceScoreMatch
import ColdStartV13.V0808InitialNativePositionGauge

/-! Price the whole (not just centered/defect) position score of the genuine
upper frame at an admitted precision. The old term is exactly its canonical
same-history Fisher, not a free terminal constant. -/
namespace ColdStartV13.V0808GainStarUpperPositionFull
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open V0808GainPhysicalSplitMap (split)
open V0808GainConditionalHaar.SideMap (side)
open V0808GainConditionalHaar.NativeConditional (sideTotal)
open V0808GainUpperSideThinLog (conditionalLog)
open VisitPositionMixedScore (posScore)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808CanonicalOldLikelihood (canonical)
open V0808GainStarUpperPositionPrice (charge)
open V0808OldPositionFisher (prior potential)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open GibbsCurvature
open GaussianConvolution (smoothedPotential)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open VisitActualNativeMomentumEnergy (rawRead)
open VisitStackOriginalWeightedScore (dx)
open VisitStackFullSourceLaw (rawLog)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private theorem add_price {T Y : Type*} [MeasurableSpace T] [NormedAddCommGroup Y]
    (Γ : Measure T) (U V : T→Y) {B : ℝ} (hV : MemLp V 2 Γ)
    (hB : (∫y,‖V y‖^2 ∂Γ)≤B) :
    (∫⁻y,ENNReal.ofReal (‖U y‖^2) ∂Γ) ≤
      2*(ENNReal.ofReal B+(∫⁻y,ENNReal.ofReal (‖U y-V y‖^2) ∂Γ)) := by
  have hI : Integrable (fun y=>‖V y‖^2) Γ := hV.integrable_norm_pow (p:=2) (by norm_num)
  have hRaw : (∫⁻y,ENNReal.ofReal (‖V y‖^2) ∂Γ)≤ENNReal.ofReal B := by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hB
  have hM : AEMeasurable (fun y=>ENNReal.ofReal (‖V y‖^2)) Γ :=
    hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻y,(2 : ℝ≥0∞)*(ENNReal.ofReal (‖V y‖^2)+ENNReal.ofReal (‖U y-V y‖^2)) ∂Γ := by
      apply lintegral_mono
      intro y
      have hN : ‖U y‖≤‖U y-V y‖+‖V y‖ := by
        simpa only [sub_add_cancel] using norm_add_le (U y-V y) (V y)
      have hSq : ‖U y‖^2≤2*(‖V y‖^2+‖U y-V y‖^2) := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hN 2,sq_nonneg (‖U y-V y‖-‖V y‖)]
      have he := ENNReal.ofReal_le_ofReal hSq
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] using he
    _ = 2*((∫⁻y,ENNReal.ofReal (‖V y‖^2) ∂Γ)+(∫⁻y,ENNReal.ofReal (‖U y-V y‖^2) ∂Γ)) := by
      rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left' hM]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add hRaw le_rfl)

def upper (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (ζ : Reduction C.p C.H)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) (y : State d (M C.p h)) : X :=
  let j := Fin.last (physicalCount C.p h+size C.p h)
  let w := side (split j y)
  let μ := gibbs (scaledPotential C.U C.a)
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := obs E (raw (k p) b)
  posScore (conditionalLog μ (1-∑i,(c i)^2) (lift c).adjoint j w.1 f (sideTotal j w.1 f)) w.2

/-- The sole second term is precisely the quantitatively paid charge
of V0808GainStarUpperPositionPrice.actual. No separate upper-side
integrability or score hypothesis is assumed. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : StarMaterial C H E c)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let Γ := observed Λ ζ s p H E
    (∫⁻y,ENNReal.ofReal (‖upper C H E c ζ k s p y‖^2) ∂Γ)≤
      2*(ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1)
        (pastLengths (step+1) history))+(∫⁻y,charge C H E c ζ k s p y ∂Γ)) := by
  intro Λ ℓ P k Γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let J := smoothedPotential (prior C) 1
  let V := fun y=>VisitTerminalRoughSelectedFisher.score (k p) J (rawRead b (E.symm y))
  let U₀ := fun y=>dx (fderiv ℝ (rawLog (prior C) (raw (k p) b)) (E.symm y))
  have hJ : J=potential C := by
    funext x
    simpa only [J,potential,one_pow] using V0808InitialNativePositionGaugeRef.smoothed_log (prior C) 1 x
  obtain ⟨hk,hkp,hlaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 p hp
  have hcont : Continuous E ∧ Continuous E.symm := by
    obtain ⟨E₀,rfl,_,h₁,h₂,_⟩ := hm
    have he := VisitTerminalFullArrayPack.actual E₀ h₁ h₂
    exact ⟨he.1.continuous,he.2.1.continuous⟩
  have hb : U₀=V := by
    funext y
    have hx := V0808GainRawHighPosition.read_exact C (k p) hk hkp b (E.symm y)
    have hz := V0808InitialSourceScoreMatch.absolute_eq (k p) hk hkp (potential C) (rawRead b (E.symm y))
    change _ = VisitTerminalRoughSelectedFisher.score (k p) J (rawRead b (E.symm y))
    rw [hJ]
    exact hx.trans hz
  have hs₀ := V0808GainRawHighPosition.paid C H h ξ history step ζ hs hp E hcont.1 hcont.2
    (k p) hk hkp hlaw
  change MemLp U₀ 2 Γ ∧ (∫ y,‖U₀ y‖^2 ∂Γ)≤_ at hs₀
  rw [hb] at hs₀
  exact add_price Γ (upper C H E c ζ k s p) V hs₀.1 hs₀.2

end
end ColdStartV13.V0808GainStarUpperPositionFull
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionFull.actual
#print axioms ColdStartV13.V0808GainStarUpperPositionFull.actual
