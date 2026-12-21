import ColdStartV13.VisitGeneralHPrice
import ColdStartV13.VisitGeneralHEnvelope
import ColdStartV13.VisitGeneralHBesselInputs
import ColdStartV13.VisitActualPhysicalClockPrice
namespace ColdStartV13.VisitGeneralHAugmented
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralHPrice
open ColdStartV13.VisitGeneralSelectedScore (chosen)
open ColdStartV13.VisitGeneralHField (block jet)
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

theorem from_density (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {g dg : ℝ→ℝ} {a v σ η : ℝ} (Wg : Chart g dg a v σ η) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hHi : ∀ x, κhi x = retainedLaw (κ x) (g v))
    (J A : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hPSD : ∀ x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : X → V K →L[ℝ] X) (hN : ContDiff ℝ 1 N)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)

    (R : X → ℝ) (hR : Continuous R) (hRpos : ∀ x, 0 < R x)
    (q : S → ℝ≥0∞) (hμ : ν ⊗ₘ κhi = ((volume : Measure X).prod volume).withDensity q)
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hTail : ∀ᵐ y ∂(volume : Measure X).prod volume, q y ≤ ENNReal.ofReal (C*Real.exp (-b*‖y‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ D*(1+‖x‖)^n)
    (hDN : ∀ x i, ‖fderiv ℝ N x (std i)‖ ≤ D*(1+‖x‖)^n) :
    let μ := ν ⊗ₘ κhi
    let t := time g v
    let U := relativeJointLog κ A (g v)
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*g v))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) (g v) z.2
    let w := fun p => momScore (G p)
    (∀ z, q z = ENNReal.ofReal (R z.1*(stdDensity z.2*Real.exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p)) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) →
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (chosen w t a χ y.2 y.1))+
      jet w t a χ y.1 y.2 ∂μ) ≤
      (besselFactor v σ)*((∫ y, ‖wh y‖^2 ∂μ)+(v^2/(2*σ))*(∫ y, ‖f y‖^2 ∂μ)) := by
  intro μ t U G M f wh w hDen hU hScore hG hW h0 h1 h2 hWG
  have htM : Measurable t := measurable_const.sub (Real.measurable_log.comp Wg.measurable)
  have htP (p : ℝ) (hp : p∈Icc a (a+1)) := (attenuation Wg.toWindow hp).1
  have hvv : v∈Icc a v := ⟨by linarith [Wg.gap],le_rfl⟩
  have hβ₀ := Wg.positive _ hvv
  have hn := (Wg.bounds hvv).1
  have hβ : (g v)^2<1 := by linarith
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  have hr : ∀ᵐ p ∂ρ, p ∈ Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hMoment : ExponentialSquareMoment.HasMoment μ := by
    dsimp only [μ]
    rw [hμ]
    exact VisitAdjointDensityMoment.pair_density_exponential_moment hb hC q hTail
  have hM : Continuous M := hNRoot_continuous J hJ hPSD N hN
  let CM := 1+D+(Fintype.card I : ℝ)*D^2
  have hCM : 0≤CM := by unfold CM; positivity
  have hMG : ∀ x, ‖M x‖ ≤ CM*(1+‖x‖)^n := augmented_root_polynomial J hJ hPSD N n hD hD hH hDN
  obtain ⟨hCond,hDE⟩ := actual_upper_density_inputs U hU R hR hRpos q hDen hb hC hTail n hD hScore
  have hκ (x : X) : κhi x = (stdGaussian X).tilted (U x) :=
    (hHi x).trans (relative_joint_likelihood_tilt κ A hβ x).2
  obtain ⟨hSw,hLw,hSf,hLf,hFe⟩ := actual_upper_score_price_inputs ν κhi U hU hκ M hM q hμ hb hC hTail
    hCond n n hD hCM hScore hMG
  have he : (fun z : S => M z.1 (momScore (Function.uncurry U) z)) = wh :=
    funext fun z => weighted_momScore_eq κ A (g v) M z (hU.differentiable (by decide) z)
  rw [he] at hSw hLw
  obtain ⟨hQI,hNorm,hDif,hKer,hInt,hHχ,hQχ⟩ :=
    VisitGeneralHBesselInputs.window_inputs μ hMoment t htM (fun p hp => (htP p hp).le) χ hχM hχ M hM G hG n n hCM hD hMG
      hW h0 h1 h2 hWG
  have hEnv (y : S) : positionEnvelope ((bumpLaw a χ).prod Γ) (block w t y.2) y.1 := by
    refine VisitGeneralHEnvelope.clock_position_envelope_of_polynomial w t htM (fun p hp => (htP p hp).le) χ (fun p => (hχ p).2)
      hW h1 h2 y.1 y.2 (s:=Metric.ball y.1 1) (Metric.ball_mem_nhds _ zero_lt_one)
      (C:=D*(2+‖y.1‖)^n) (by positivity) n ?_
    intro x hx p hp o
    obtain ⟨_,h1',h2'⟩ := hWG p hp (x,o)
    exact ⟨h1'.trans (local_polynomial D hD n y.1 x o hx),h2'.trans (local_polynomial D hD n y.1 x o hx)⟩
  have hUD (o : X) : Differentiable ℝ (fun x => U x o) :=
    (hU.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const o))
  have hC2 := hr.mono fun p hp => And.intro (hG p hp) (((hM.comp continuous_fst).clm_apply (hW p hp).continuous).stronglyMeasurable)
  have hcurv := VisitGeneralHProjection.curvature ν κ κhi Wg hβ₀ hβ hHi A M hSw hLw hC2
  have hpprice := VisitGeneralHProjection.position ν κ κhi Wg hHi A χ hχM hχ (.of_forall hUD)
    hSf hLf hFe (hr.mono fun p hp => hG p hp) (hr.mono fun p hp => hDE (t p) (htP p hp)) hQI
  have hsplit : ∀ᵐp∂ρ, Integrable (fun o : S => ‖M o.1 (w p o)‖^2) (retainedLower μ (t p)) ∧
      Integrable (mixedEnergy (G p)) (retainedLower μ (t p)) := by
    filter_upwards [hcurv,hQI] with p h q
    exact ⟨h.1.integrable_norm_pow (p:=2) (by norm_num),q⟩
  have hT := time_bound Wg ha hv.1
  exact composed μ t hT.1 hT.2 χ hχM hχ M G hM (∫y,‖wh y‖^2 ∂μ) (∫y, ‖f y‖^2 ∂μ)
    (integral_nonneg fun _ => sq_nonneg _) ((VisitDerivativeBump.bumpLaw_supported a χ).mono fun p hp => hW p hp)
    (.of_forall hEnv) hNorm hDif hKer hInt hsplit hHχ hQχ (hcurv.mono fun _ h => h.2) hpprice

end
end ColdStartV13.VisitGeneralHAugmented
#print axioms ColdStartV13.VisitGeneralHAugmented.from_density
