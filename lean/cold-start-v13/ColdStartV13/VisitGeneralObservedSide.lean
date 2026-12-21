import ColdStartV13.VisitGeneralSideFrame
import ColdStartV13.VisitGeneralSideObservation
import ColdStartV13.VisitGeneralSidePhysical
import ColdStartV13.VisitGeneralOneObservation
import ColdStartV13.VisitGeneralEasySourcePrice
import ColdStartV13.VisitGeneralMixedJoin
import ColdStartV13.VisitGeneralSideNormalize
namespace ColdStartV13.VisitGeneralObservedSide
open ColdStartV13.VisitActualPhysicalClockPrice
open ColdStartV13.VisitActualPricedPositionPair
open ColdStartV13.VisitMatrixPositionCutoff (scoreCost localDiv)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open scoped RealInnerProductSpace Gradient
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot hNRoot_continuous)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitClockCurvatureInput (actual_clock_curvature_input)
open ColdStartV13.VisitClockPositionInput (actual_clock_position_input)
open ColdStartV13.VisitClockPositionPricing (actual_clock_position_price)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore derivativeEnvelope)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ContDiff ENNReal Topology
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Op" => (X →L[ℝ] X)
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitActualUpperDensityInputs (actual_upper_density_inputs local_polynomial)
open ColdStartV13.VisitActualUpperPositionPriceInputs (actual_upper_score_price_inputs)
open ColdStartV13.VisitActualWindowBesselPriceInputs (actual_window_bessel_price_inputs)
open ColdStartV13.VisitAdjointRootGrowth (augmented_root_polynomial)
open ColdStartV13.VisitClockPositionEnvelope (clock_position_envelope_of_polynomial)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitClockPositionInput (relative_joint_likelihood_tilt)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitActualClockPositionPricing (actual_clock_augmented_position_price)
set_option maxHeartbeats 450000
set_option maxSynthPendingDepth 16


open ColdStartV13.VisitHardActualSource ColdStartV13.VisitSelectedDensitySpectralPrice
open ColdStartV13.VisitHardClosedIdentity (endpt)
open ColdStartV13.VisitPhysicalClockPricePair
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitSpectralTailDecay (threshold)
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitHardDensityCorrection
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ENNReal


open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity stdGaussian_eq_density)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitHardGainSections
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedSelectedOperator
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitInterpolatedMomentumPrice
open scoped MeasureTheory ProbabilityTheory ENNReal

open Real
open ColdStartV13.VisitHardWindowEnergy ColdStartV13.VisitHardPricedEndpoint
open ColdStartV13.VisitHardClosedIdentity ColdStartV13.VisitHardSourceWindow
open ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitHardJointCorrection ColdStartV13.VisitHardSourceGrowth
open ColdStartV13.VisitHardCorrectionWindow (jac)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitHardSignedBudget ColdStartV13.VisitHardActualAbsolute
open ColdStartV13.VisitHardAbsoluteBudget ColdStartV13.VisitActualEasyRead
open ColdStartV13.VisitEasySourcePrice ColdStartV13.VisitActualMixedJoin
variable [DecidableEq K]

open ColdStartV13.VisitGeneralGainClock
set_option maxHeartbeats 1000000
open ColdStartV13.VisitGeneralSideFrame
/-- Explicit raw-data to local affine slack claim. There is no imposed
bound on the fourth moment at any particular side value. -/
theorem fibre (d : Frame I K) {a v σ η C L : ℝ}
    (r : Regular d a v σ η) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hi : v≤100*L+13)
    (hfin : d.fourth v≠⊤) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    Integrable (d.E v) ζ ∧ (∫p,|d.E v p| ∂ζ) ≤ (2*VisitGeneralMixedNormalize.price C L σ η)*
      √d.F*√(d.G v+(2:ℝ)^(-4*L)*(1+(d.fourth v).toReal/(2:ℝ)^(L*C))) := by
  obtain ⟨m,Dφ,hDφ,hφG⟩ := r.markPoly
  obtain ⟨b,hb,C₀,hC₀,hTail⟩ := r.highTail
  obtain ⟨n,D,hD,hH,hDN,hS,hG⟩ := r.polynomial
  exact VisitGeneralSideObservation.one_observation d.ν d.κ d.Hi r.chart ha hv r.high d.J d.A d.J2 r.convex d.N r.matrix
    r.contract r.reference r.polyJ r.polyN d.ψ d.φ r.projected r.markMeas r.markJac r.markDer m hDφ hφG
    r.marginalMeas r.marginalLaw (ENNReal.toReal_nonneg) hb hC₀ hC hL hd hdl hi n hD hH hDN hTail
    ((ENNReal.ofReal_toReal hfin).symm.le) r.upperSmooth hS r.lowSmooth r.momSmooth r.momMeas r.momMeas₁ r.momMeas₂ r.momMeas₃ hG
    r.prim r.posMeas r.posJac r.windowJets

/-- Signed mixed derivatives with arbitrary retained side information,
evaluated on the true unconditioned law. The only fourth-moment bound is
the single joint one in the manuscript; Gaussian parameters, regularity
constants and the raw conditional fourth may be unbounded across the sides. -/
theorem integrated {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) [IsProbabilityMeasure P]
    (s : Θ→Frame I K) (high : Kernel Θ S) [IsMarkovKernel high] (hHi : ∀θ,high θ=(s θ).μ)
    {a v σ η C L : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hC : 0≤C) (hL : 1≤L) (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hi : v≤100*L+13)
    (hr : ∀ᵐθ∂P, Regular (s θ) a v σ η) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let e := fun q : Θ×ℝ => (s q.1).E v q.2
    let fψ := fun q : Θ×S=>‖(s q.1).ψ q.2‖^2
    let gu := fun q : Θ×S=>‖(s q.1).pos v q.2‖^2
    let gw := fun q : Θ×S=>‖(s q.1).weighted v q.2‖^2
    let z4 := fun q : Θ×S=>‖(s q.1).pos v q.2-gradient (s q.1).J q.2.1‖^4
    Measurable (fun q : Θ×ℝ=>time (s q.1).gain v q.2) →
    Measurable (fun q : (Θ×ℝ)×S=>(s q.1.1).pay v q.1.2 q.2) →
    Integrable fψ (P ⊗ₘ high) → Integrable gu (P ⊗ₘ high) → Integrable gw (P ⊗ₘ high) →
    Integrable z4 (P ⊗ₘ high) → (∫q,z4 q ∂P ⊗ₘ high)≤(2:ℝ)^(L*C) →
    Integrable e (P.prod ζ) ∧ Integrable (fun p=>∫θ,e (θ,p) ∂P) ζ ∧
      (∫p,|∫θ,e (θ,p) ∂P| ∂ζ)≤(4*VisitGeneralMixedNormalize.price C L σ η)*
      √(∫ q,fψ q ∂P ⊗ₘ high)*√((∫q,gu q+gw q ∂P ⊗ₘ high)+(2:ℝ)^(-4*L)) := by
  intro ζ e fψ gu gw z4 ht hpay hF hU hW hZ hMean
  let ζF := fun θ : Θ=>∫q,fψ (θ,q) ∂high θ
  let ζU := fun θ : Θ=>∫q,gu (θ,q) ∂high θ
  let ζW := fun θ : Θ=>∫q,gw (θ,q) ∂high θ
  let Z := fun θ : Θ=>∫q,z4 (θ,q) ∂high θ
  let R := VisitGeneralMixedNormalize.price C L σ η
  let ε := (2:ℝ)^(-4*L)
  let M := (2:ℝ)^(L*C)
  have hM : 0<M := by dsimp [M]; positivity
  have hε : 0≤ε := by dsimp [ε]; positivity
  have hF' : Integrable ζF P := hF.integral_compProd
  have hU' : Integrable ζU P := hU.integral_compProd
  have hW' : Integrable ζW P := hW.integral_compProd
  obtain ⟨θ,hreg⟩ := hr.exists
  have hσ := hreg.chart.rate
  have hη := hreg.chart.positiveNoise
  have hR : 0≤R := by
    unfold R VisitGeneralMixedNormalize.price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    have hL₀ : 0≤L := by linarith
    positivity
  have hloc (θ : Θ) (r : Regular (s θ) a v σ η) (hz : Integrable (fun q=>z4 (θ,q)) (high θ)) :
      Integrable ((s θ).E v) ζ ∧ (∫p,|(s θ).E v p| ∂ζ)≤2*R*√(ζF θ)*√(ζU θ+ζW θ+ε*(1+Z θ/M)) := by
    have hz₀ : 0≤ᵐ[high θ] (fun q=>z4 (θ,q)) := .of_forall fun q=>pow_nonneg (norm_nonneg _) _
    have hzEq : ENNReal.ofReal (Z θ)=(s θ).fourth v := by
      dsimp only [Z,Frame.fourth]
      rw [ofReal_integral_eq_lintegral_ofReal hz hz₀,hHi θ]
    have hzfin : (s θ).fourth v≠⊤ := hzEq ▸ ENNReal.ofReal_ne_top
    have hZ₀ : 0≤Z θ := integral_nonneg_of_ae hz₀
    have hZw : ((s θ).fourth v).toReal=Z θ := by rw [←hzEq,ENNReal.toReal_ofReal hZ₀]
    have h := fibre (s θ) r ha hv hC hL hd hdl hi hzfin
    dsimp only at h
    rw [hZw] at h
    dsimp only [ζF,ζU,ζW]
    rw [hHi θ]
    exact h
  have z0 (q : Θ×S) : 0≤z4 q := pow_nonneg (norm_nonneg _) _
  have hzF := (Measure.integrable_compProd_iff hZ.aestronglyMeasurable).mp hZ |>.1
  have h := VisitGeneralSidePhysical.actual_side_clock P ζ high (fun q : Θ×ℝ=>time (s q.1).gain v q.2) ht
    ζF (fun θ=>ζU θ+ζW θ) hF' (hU'.add hW')
    (.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _)
    (.of_forall fun _=>add_nonneg (integral_nonneg fun _=>sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _))
    z4 z0 hZ (fun q : (Θ×ℝ)×S=>(s q.1.1).pay v q.1.2 q.2) hpay (mul_nonneg (by norm_num : (0:ℝ)≤2) hR) hε hM hMean
    (by
      filter_upwards [hr,hzF] with θ r hz
      simp only [hHi θ]
      have hpre := hloc θ r hz
      refine ⟨?_,?_⟩
      · change Integrable ((s θ).E v) ζ
        exact hpre.1
      · change (∫p,|(s θ).E v p| ∂ζ) ≤ 2*R*√(ζF θ)*√(ζU θ+ζW θ+ε*(1+(∫q,z4 (θ,q) ∂(s θ).μ)/M))
        have he : Z θ = ∫q,z4 (θ,q) ∂(s θ).μ := by dsimp only [Z]; rw [hHi θ]
        rw [←he]; exact hpre.2)
  dsimp only at h
  simp_rw [hHi] at h
  refine ⟨h.1,h.2.1,h.2.2.trans_eq ?_⟩
  rw [show (∫q,gu q+gw q ∂P ⊗ₘ high) = (∫q,gu q ∂P ⊗ₘ high)+(∫q,gw q ∂P ⊗ₘ high) from integral_add hU hW]
  rw [Measure.integral_compProd hF,Measure.integral_compProd hU,Measure.integral_compProd hW,integral_add hU' hW']
  dsimp only [ζF,ζU,ζW,R,ε]; ring
end
end ColdStartV13.VisitGeneralObservedSide
#print axioms ColdStartV13.VisitGeneralObservedSide.integrated
