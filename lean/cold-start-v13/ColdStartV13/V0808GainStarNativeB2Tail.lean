import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2TailTable
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.V0808GainOldEntropy

/-! The two terminal precision windows of the B2 correction are paid on
the same full-tree chart and old physical law as the signed gain.
The bound uses their actual integrated table cost, not a pointwise cap. -/
namespace ColdStartV13.V0808GainStarNativeB2Tail
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientWeightedTable (billRows)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open V0808GainB2IntegratedGeometry (cost spare)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open V0808GainUniformPhysicalTangent (test test_mass)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open VisitPrecisionAverage (endPoint)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open V0808CanonicalOldLikelihood (canonical)
open GibbsCurvature
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

/-- Exact cost and normalized τ=1 mark used in the original star bill. -/
def payoff (C : Data d) (H : C.H=h+1) (E : S C≃S C) (ζ : Reduction C.p (h+1))
    (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ) (s p : ℝ) (y : S C) : ℝ≥0∞ :=
  let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
  let R := (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
  cost std E R (test ζ s) (column (H ▸ ζθ : Reduction C.p (h+1)) s p)
    (k p) 1 (spare C ζθ s p) p y

theorem at_precision (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hk : ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) :
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    (∫⁻ y,payoff C H E ζ θ k s p y ∂observed Λ ζθ s p H E)≤
      ENNReal.ofReal (C.q⁻¹^100*C.a)*
        (∫⁻ x,billRows C (1/2) (oneClock C) (Λ.condKernel x) x ζθ s p ∂Λ.fst) := by
  intro ζθ
  obtain ⟨_,_,hE,hI,hPos,_,_⟩ := V0808GainStarNativeB2.material C H E c hStar
  have hCert : V0808GainB2Pointwise.Certificate C H E :=
    V0808GainStarNativeB2.certificate C H E c hStar
  have hTest : ∑i,(test ζ s i)^2≤4 :=
    (test_mass C.p1 ζ s).trans ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  have ht : (1/2:ℝ)∈Icc 0 (1/2) := by norm_num
  have hτ : (1:ℝ)^2≤1 := by norm_num
  obtain ⟨hM,hPoint⟩ := V0808GainB2SelectedOmega.exact_sample std C H E hE hI hPos hCert
    ht hτ (oneClock C) Λ ζθ hs hp (k p) hk.1 hk.2.1 hk.2.2 (test ζ s) hTest
  exact VisitStackAuxiliaryFixedLengthOmegaW.at_length C H ht (oneClock C) Λ ζθ hs hp E
    hE.continuous.measurable (ENNReal.ofReal (C.q⁻¹^100*C.a)) ENNReal.ofReal_ne_top
    (payoff C H E ζ θ k s p) hM hPoint

theorem endpoint (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let P := endPoint C.L
    (∫⁻ p in Ioc P (P+2),∫⁻ y,payoff C H E ζ θ k s (max 10 p) y
        ∂observed Λ ζθ s (max 10 p) H E)≤
      2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*Data.excess Λ ν) := by
  intro ζθ P
  let B := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let J := fun p : ℝ=>∫⁻ x,billRows C (1/2) (oneClock C) (Λ.condKernel x) x ζθ s (max 10 p) ∂Λ.fst
  have hJ : (∫⁻ p in Ioc P (P+2),J p)≤2*Data.excess Λ ν :=
    V0808GainB2TailTable.endpoint C (by norm_num : (1/2:ℝ)∈Icc 0 (1/2))
      (oneClock C) Λ ν hKL ζθ hs
  calc
    _≤∫⁻ p in Ioc P (P+2),B*J p := by
      apply lintegral_mono
      intro p
      have hp : (10:ℝ)≤max 10 p := le_max_left _ _
      exact at_precision C H E c hStar Λ ζ θ k hs hp (hk _ hp)
    _=B*(∫⁻ p in Ioc P (P+2),J p) := lintegral_const_mul' B J ENNReal.ofReal_ne_top
    _≤B*(2*Data.excess Λ ν) := mul_le_mul' le_rfl hJ
    _=_ := by
      change B*(2*Data.excess Λ ν)=2*(B*Data.excess Λ ν)
      rw [←mul_assoc,mul_comm B 2,mul_assoc]

/-- Both the likelihood and the finite entropy here come from the
original history, so no tail estimate or law hypothesis is imposed. -/
theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let Q := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical Q ℓ ξ
    let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let P := endPoint C.L
    (∫⁻ p in Ioc P (P+2),∫⁻ y,payoff C H E ζ θ k s (max 10 p) y
        ∂observed Λ ζθ s (max 10 p) H E)≤
      2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*Data.excess Λ ν) := by
  intro Λ ℓ Q k ν ζθ P
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  exact endpoint C H E c hStar Λ ν (V0808GainOldEntropy.actual C.frame h hξ history step μ)
    ζ θ k (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2 hs

end
end ColdStartV13.V0808GainStarNativeB2Tail
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2Tail.at_precision
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2Tail.endpoint
#assert_standard_axioms ColdStartV13.V0808GainStarNativeB2Tail.actual
#print axioms ColdStartV13.V0808GainStarNativeB2Tail.actual
