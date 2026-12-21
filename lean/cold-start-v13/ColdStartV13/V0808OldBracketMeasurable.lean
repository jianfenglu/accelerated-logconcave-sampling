import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808ZeroClockPaidL1
import ColdStartV13.OuterTableColumns

/-! Absolute integrability of the original zero-clock bracket mean.
The finite-precision likelihood family is one explicit canonical
formula and the observed draw is always the same original old phase
with a fresh standard momentum observation. -/
namespace ColdStartV13.V0808OldBracketL1
open Set MeasureTheory ProbabilityTheory InformationTheory WithLp ContinuousLinearMap InnerProductSpace
open scoped ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw observeMomentum)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff pairDensity pairDensity_contDiff)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808ZeroClockPosition (compact)
open ColdStartV13.V0808ZeroClockProduct (oldProduct momentum)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808ZeroClockPaidL1 (excess)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint normalization normalization_pos)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem old_product_measurable (P : Measure X) [IsProbabilityMeasure P]
    (k : ℝ→Joint X→ℝ) (hk : Measurable (Function.uncurry k))
    (hs : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y)) :
    Measurable (fun z : ℝ×S=>oldProduct P (k (max 10 z.1)) (precisionGain (max 10 z.1)) z.2) := by
  let c := fun p : ℝ=>max 10 p
  have hc : Measurable c := measurable_const.max measurable_id
  let T : S→Joint X := WithLp.toLp 2
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hTc : ContDiff ℝ 2 T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  let H := fun (p : ℝ) (z : S)=>Real.log (compact (k (c p)) z)
  let M := fun (p : ℝ) (z : S)=>mid (k (c p)) z
  have hk' : Measurable (fun z : ℝ×S=>k (c z.1) (T z.2)) :=
    hk.comp ((hc.comp measurable_fst).prodMk (hT.comp measurable_snd))
  have hH : Measurable (Function.uncurry H) :=
    Real.measurable_log.comp (((pairDensity_contDiff stdDensity stdDensity_contDiff).continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ℝ×S→S))).mul hk')
  have hM : Measurable (Function.uncurry M) := Real.measurable_log.comp hk'
  have hs' (p : ℝ) := hs (c p) (le_max_left _ _)
  have hHD (p : ℝ) : Differentiable ℝ (H p) := by
    have h0 := (pairDensity_contDiff (E:=X) stdDensity stdDensity_contDiff).mul ((hs' p).1.comp hTc)
    exact (h0.log (fun z=>(mul_pos (mul_pos (VisitComplementDensity.stdDensity_pos z.1)
      (VisitComplementDensity.stdDensity_pos z.2)) ((hs' p).2 _)).ne')).differentiable (by norm_num)
  have hMD (p : ℝ) : Differentiable ℝ (M p) :=
    (((hs' p).1.log (fun y=>((hs' p).2 y).ne')).comp hTc).differentiable (by norm_num)
  let I := (compL ℝ X S ℝ).flip (inl ℝ X X)
  let J := (compL ℝ X S ℝ).flip (inr ℝ X X)
  let V := fun x : X=>-logDensity P 1 x
  have hV : Continuous (gradient V) := (toDual ℝ X).symm.continuous.comp
    (((logDensity_contDiff P zero_lt_one 2).neg).continuous_fderiv (by norm_num))
  have hβ : Measurable precisionGain := by unfold precisionGain;fun_prop
  have hU : Measurable (fun z : ℝ×S=>position (compact (k (c z.1))) V z.2) :=
    ((toDual ℝ X).symm.continuous.measurable.comp (I.continuous.measurable.comp
      (V0808BorelSpatialJets.fderiv_joint H hH hHD))).add
      (hV.measurable.comp (measurable_fst.comp measurable_snd))
  have hZM : Measurable (fun z : ℝ×S=>(toDual ℝ X).symm ((precisionGain (c z.1))⁻¹ •
      J (fderiv ℝ (M z.1) z.2))) :=
    (toDual ℝ X).symm.continuous.measurable.comp
      (((hβ.comp (hc.comp measurable_fst)).inv).smul
        (J.continuous.measurable.comp (V0808BorelSpatialJets.fderiv_joint M hM hMD)))
  have hEq (z : ℝ×S) : momentum (k (c z.1)) (precisionGain (c z.1)) z.2 =
      (toDual ℝ X).symm ((precisionGain (c z.1))⁻¹ • J (fderiv ℝ (M z.1) z.2)) := by
    have h := ((hMD z.1 z.2).hasFDerivAt.comp z.2.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.2.1 z.2.2)).fderiv
    unfold momentum
    rw [show fderiv ℝ (fun w=>mid (k (c z.1)) (z.2.1,w)) z.2.2=J (fderiv ℝ (M z.1) z.2) from h]
  have hZ : Measurable (fun z : ℝ×S=>momentum (k (c z.1)) (precisionGain (c z.1)) z.2) := by
    simp only [hEq]
    exact hZM
  exact (show Continuous (fun z : X×X=>inner ℝ z.1 z.2) from
    continuous_inner).measurable.comp (hU.prodMk hZ)

theorem support (L : ℝ) :
    ∀ᵐ p ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L) := by
  unfold bracketMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem bracket_probability {L : ℝ} (hL : 1≤L) : IsProbabilityMeasure (bracketMeasure L) := by
  let P := endPoint L
  have hP : 10≤P := by dsimp [P,endPoint];linarith
  have hN := normalization_pos hL
  let f := fun p : ℝ=>Real.exp (-p)/normalization L
  have hf : Continuous f := by dsimp [f];fun_prop
  have hi : IntegrableOn f (Ioc 10 P) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hP).mp
    (hf.intervalIntegrable 10 P)
  constructor
  rw [bracketMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻p in Ioc 10 P,ENNReal.ofReal (f p))=1
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun p=>div_nonneg (Real.exp_nonneg _) hN.le))]
  rw [←intervalIntegral.integral_of_le hP]
  unfold f
  rw [intervalIntegral.integral_div,show (∫p in (10:ℝ)..P,Real.exp (-p))=normalization L from rfl,
    div_self hN.ne',ENNReal.ofReal_one]

def law (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) (p : ℝ) :
    Measure S :=
  momentumObservedLaw (phaseLaw C.frame depth ξ hist (step+1))
    (precisionGain p) (√(1-(precisionGain p)^2))

def likelihood (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) :
    ℝ→Joint X→ℝ :=
  V0808CanonicalOldLikelihood.canonical (scheduledPreNoise C.frame depth ξ hist step)
    (length (hist step).1 (hist step).2) ξ

def mean (C : Data d) (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) (p : ℝ) : ℝ :=
  ∫ y,oldProduct (prior C) (likelihood C depth ξ hist step p) (precisionGain p) y
    ∂law C depth ξ hist step p

end
end ColdStartV13.V0808OldBracketL1

#assert_standard_axioms ColdStartV13.V0808OldBracketL1.old_product_measurable
#print axioms ColdStartV13.V0808OldBracketL1.old_product_measurable
#assert_standard_axioms ColdStartV13.V0808OldBracketL1.support
#print axioms ColdStartV13.V0808OldBracketL1.support
#assert_standard_axioms ColdStartV13.V0808OldBracketL1.bracket_probability
#print axioms ColdStartV13.V0808OldBracketL1.bracket_probability
