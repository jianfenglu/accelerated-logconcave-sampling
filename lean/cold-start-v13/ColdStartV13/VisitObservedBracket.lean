import ColdStartV13.VisitMixedCanonicalWindow
import ColdStartV13.VisitMixedBracketTail


namespace ColdStartV13.VisitObservedBracket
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
open ColdStartV13.VisitActualMixedBudget ColdStartV13.VisitMixedPrecisionPolynomial
open ColdStartV13.VisitHardSignedPosition (lowerLaw)
open ColdStartV13.VisitHardActualLowerLaw (refLog physical_lower_reference interpolated_lower_reference)
open ColdStartV13.VisitSelectedMomentumQ (physical_clock_lower_gain)
open ColdStartV13.VisitMixedCanonicalWindow ColdStartV13.VisitManuscriptOneObservation
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
set_option synthInstance.maxSize 2048
def markEnergy (ν : Measure X) (Hi : ℝ→Kernel X X) (φ : ℝ→S→V K) (v : ℝ) :=
  ∫z, ‖φ v z‖^2 ∂ν ⊗ₘ Hi v
def scoreEnergy (ν : Measure X) (κ : Kernel X X) (Hi : ℝ→Kernel X X)
    (A J : X→ℝ) (hJ : ContDiff ℝ 2 J) (N : X→V K→L[ℝ] X) (g : ℝ→ℝ) (v : ℝ) :=
  (∫ z, ‖upperPositionScore (relativeJointLog κ A (g v)) z.1 z.2‖^2 ∂ν ⊗ₘ Hi v)+
  ∫ z, ‖weightedScore (κ z.1) (hNRoot J hJ N z.1) (g v) z.2‖^2 ∂ν ⊗ₘ Hi v
/-- Original density/field bounds and projected mark, not a mixed price or a bound on conditional fourth moments. -/
def Raw (ν : Measure X) [IsProbabilityMeasure ν] (κ hi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel hi] (J A : X→ℝ)
    (N : X→V K→L[ℝ]X) (φ : ℝ→S→V K) (C L c a v β : ℝ) : Prop :=
  let μ := ν ⊗ₘ hi
  let t := ouPrecisionClock c v
  let U := relativeJointLog κ A β
  let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*β))
  let f := fun z : S => upperPositionScore U z.1 z.2
  let w := fun p => momScore (G p)
  ∃ (m n : ℕ) (Dφ D b C₀ : ℝ), 0≤Dφ ∧ 0≤D ∧ 0<b ∧ 0≤C₀ ∧
    ProjectedMark ν hi c a v (φ v) φ ∧
    Measurable (Function.uncurry φ) ∧ Measurable (fun q : ℝ×S => fderiv ℝ (φ q.1) q.2) ∧
    (∀p∈Icc a (a+1), ∀z, ‖fderiv ℝ (φ p) z‖≤Dφ*(1+‖z‖)^m) ∧
    (∀x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤D*(1+‖x‖)^n) ∧ (∀x, ‖fderiv ℝ N x‖≤D*(1+‖x‖)^n) ∧
    (∀ᵐ z ∂(volume : Measure X).prod volume, exp (-J z.1)*(stdDensity z.2*exp (U z.1 z.2)) ≤ C₀*exp (-b*‖z‖^2)) ∧
    (∫⁻ z, ENNReal.ofReal (‖f z-gradient J z.1‖^4) ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^(L*C)) ∧
    ContDiff ℝ 2 (Function.uncurry U) ∧
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) ∧
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p)) ∧
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 3 (w p)) ∧
    Measurable (fun q : ℝ×S => w q.1 q.2) ∧
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) ∧
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) ∧
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (fderiv ℝ (w q.1))) q.2) ∧
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w p))) z‖≤D*(1+‖z‖)^n) ∧
    (∀p∈Icc a (a+1), Primitive (G p) (φ p)) ∧
    Measurable (fun s : ℝ×S => posScore (G s.1) s.2) ∧
    Measurable (fun s : ℝ×S => jac (fun o => posScore (G s.1) (s.2.1,o)) s.2.2) ∧
    WindowJets J G a

theorem transport_window (E Q : ℝ→ℝ) (a C : ℝ) (hi : IntegrableOn E (Icc a (a+1)))
    (hb : (∫p in Icc a (a+1),|E p|)≤C) (he : ∀p∈Icc a (a+1), Q p=|E p|) :
    IntegrableOn Q (Icc a (a+1)) ∧ (∫p in Icc a (a+1), Q p)≤C := by
  have eq : Q=ᵐ[(volume : Measure ℝ).restrict (Icc a (a+1))] fun p => |E p| :=
    (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ he)
  exact ⟨hi.abs.congr eq.symm,(integral_congr_ae eq).le.trans hb⟩

set_option maxHeartbeats 850000 in
theorem physical_multest (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (Hi : ℝ→Kernel X X) [∀v,IsMarkovKernel (Hi v)] {c : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (A J : X→ℝ) (hA : Measurable A) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 2 N) (hNop : ∀x, ‖N x‖≤1)
    (hZ : Integrable (fun x => exp (-J x)) volume) (hJP : C1Poly J) (hNP : C1Poly N)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (φ : ℝ→S→V K) {C S₀ : ℝ} (hC : 0≤C) (hS : 1≤S₀) (L : ℕ) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hlog : log (endPoint L+2)≤L)
     (hHi : ∀v x,Hi v x=retainedLaw (κ x) (absoluteGain c v)) :
    let g := absoluteGain c
    let B := canonicalLog κ A g
    let Q := fun p => |literal J B N φ p|
    let F := markEnergy ν Hi φ
    let G := scoreEnergy ν κ Hi A J hJ N g
    let P := endPoint L
    let ε := (2:ℝ)^(-4*(L:ℝ))
    (∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      Raw ν κ (Hi v) J A N φ C L c (10+j) v (g v)) →
    Measurable Q → Measurable F → Measurable G → Integrable F (bracketMeasure L) → Integrable G (bracketMeasure L) →
    (∀v∈Ioc P (P+2), F v≤(2:ℝ)^(20*(L:ℝ))*S₀ ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S₀) →
    Integrable Q (bracketMeasure L) ∧ (∫p,Q p ∂bracketMeasure L)≤
      (2*price C L*exp 3)*√((∫p,F p ∂bracketMeasure L)+ε*S₀)*√((∫p,G p ∂bracketMeasure L)+ε*S₀) := by
  intro g B Q F G P ε hRaw hQ hF hG hFI hGI hEnd
  have hLR : 1≤(L:ℝ) := by exact_mod_cast hL
  have h0P : 0≤price C L := by unfold price; dsimp only; positivity
  apply VisitMixedBracketTail.multest Q F G hQ hF hG (fun _ => abs_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) L hL h0P hS hFI hGI _ hEnd
  intro j hj v hv
  let a : ℝ := 10+j
  have ha : 10≤a := by dsimp [a]; linarith [show (0:ℝ)≤j by positivity]
  have hJr : (j:ℝ)+1≤100*(L:ℝ) := by exact_mod_cast (show j+1≤100*L by omega)
  have hvP : v≤endPoint L+2 := by dsimp [endPoint]; linarith [hv.2]
  have hvl : log v≤L := (Real.log_le_log (by linarith [hv.1,show (0:ℝ)≤j by positivity]) hvP).trans hlog
  
  obtain ⟨m,n,Dφ,D,b,C₀,hDφ,hD,hb,hC₀,hφ,hφM,hφD,hφG,hH,hDN,hTail,h4,hU,hScore,hLO,hW,h0,h1,h2,h3,hWG,hPr,hg,hjM,jets⟩ := hRaw j hj v hv
  have loc := physical_one_observation ν κ (Hi v) hc hc' ha hv (hHi v) J A hJ hPSD N hN hNop hZ hJP hNP (φ v) φ hφ hφM hφD m hDφ hφG hA hν hb hC₀ hC hLR hd hdl hvl (by unfold endPoint at hvP; linarith) n hD hH hDN hTail h4 hU hScore hLO hW h0 h1 h2 h3 hWG hPr hg hjM jets
  refine transport_window _ Q a _ loc.1 loc.2 ?_
  intro p hp
  dsimp only [Q]
  congr 1
  exact (physical_common_integral ν κ (Hi v) hc hc' ha (by dsimp [a]; linarith [hv.1]) hp (hHi v) A J hA hJ.continuous.measurable hν N φ (hLO p hp).continuous.measurable).symm

set_option maxHeartbeats 850000 in
theorem interpolated_multest (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    (Hi : ℝ→Kernel X X) [∀v,IsMarkovKernel (Hi v)] {k h : ℝ} (hk : 0≤k) (hk' : k≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (A J : X→ℝ) (hA : Measurable A) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X→V K→L[ℝ]X) (hN : ContDiff ℝ 2 N) (hNop : ∀x, ‖N x‖≤1)
    (hZ : Integrable (fun x => exp (-J x)) volume) (hJP : C1Poly J) (hNP : C1Poly N)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    (φ : ℝ→S→V K) {C S₀ : ℝ} (hC : 0≤C) (hS : 1≤S₀) (L : ℕ) (hL : 1≤L)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L) (hlog : log (endPoint L+2)≤L)
    (hWin : ∀v≤endPoint L+2, h*(v+2)≤3/2) (hHi : ∀v x,Hi v x=retainedLaw ((normalizedKernel κ k h) x) (scaledGain k h v)) :
    let g := scaledGain k h
    let B := canonicalLog (normalizedKernel κ k h) A g
    let Q := fun p => |literal J B N φ p|
    let F := markEnergy ν Hi φ
    let G := scoreEnergy ν (normalizedKernel κ k h) Hi A J hJ N g
    let P := endPoint L
    let ε := (2:ℝ)^(-4*(L:ℝ))
    (∀j : ℕ, j<100*L → ∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      Raw ν (normalizedKernel κ k h) (Hi v) J A N φ C L 0 (10+j) v (g v)) →
    Measurable Q → Measurable F → Measurable G → Integrable F (bracketMeasure L) → Integrable G (bracketMeasure L) →
    (∀v∈Ioc P (P+2), F v≤(2:ℝ)^(20*(L:ℝ))*S₀ ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S₀) →
    Integrable Q (bracketMeasure L) ∧ (∫p,Q p ∂bracketMeasure L)≤
      (2*price C L*exp 3)*√((∫p,F p ∂bracketMeasure L)+ε*S₀)*√((∫p,G p ∂bracketMeasure L)+ε*S₀) := by
  intro g B Q F G P ε hRaw hQ hF hG hFI hGI hEnd
  have hLR : 1≤(L:ℝ) := by exact_mod_cast hL
  have h0P : 0≤price C L := by unfold price; dsimp only; positivity
  apply VisitMixedBracketTail.multest Q F G hQ hF hG (fun _ => abs_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) L hL h0P hS hFI hGI _ hEnd
  intro j hj v hv
  let a : ℝ := 10+j
  have ha : 10≤a := by dsimp [a]; linarith [show (0:ℝ)≤j by positivity]
  have hJr : (j:ℝ)+1≤100*(L:ℝ) := by exact_mod_cast (show j+1≤100*L by omega)
  have hvP : v≤endPoint L+2 := by dsimp [endPoint]; linarith [hv.2]
  have hvl : log v≤L := (Real.log_le_log (by linarith [hv.1,show (0:ℝ)≤j by positivity]) hvP).trans hlog
  have hWinV := hWin v hvP
  obtain ⟨m,n,Dφ,D,b,C₀,hDφ,hD,hb,hC₀,hφ,hφM,hφD,hφG,hH,hDN,hTail,h4,hU,hScore,hLO,hW,h0,h1,h2,h3,hWG,hPr,hg,hjM,jets⟩ := hRaw j hj v hv
  have loc := interpolated_one_observation ν κ (Hi v) hk hk' hh hh' ha hv hWinV (hHi v) J A hJ hPSD N hN hNop hZ hJP hNP (φ v) φ hφ hφM hφD m hDφ hφG hA hν hb hC₀ hC hLR hd hdl hvl (by unfold endPoint at hvP; linarith) n hD hH hDN hTail h4 hU hScore hLO hW h0 h1 h2 h3 hWG hPr hg hjM jets
  refine transport_window _ Q a _ loc.1 loc.2 ?_
  intro p hp
  dsimp only [Q]
  congr 1
  exact (interpolated_common_integral ν κ (Hi v) hk hk' hh hh' ha (by dsimp [a]; linarith [hv.1]) hp hWinV (hHi v) A J hA hJ.continuous.measurable hν N φ (hLO p hp).continuous.measurable).symm
end
end ColdStartV13.VisitObservedBracket
#print axioms ColdStartV13.VisitObservedBracket.physical_multest
#print axioms ColdStartV13.VisitObservedBracket.interpolated_multest
