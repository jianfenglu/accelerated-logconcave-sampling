import ColdStartV13.V0808DirectT4ClockAELower
import ColdStartV13.VisitActualPhysicalClockPrice

/-! An exact H/clock-only receiver with analytic lower spatial inputs on
the actual padded density. Measurable Fubini only needs the likelihood
slices to agree a.e. in precision on the genuine erased side. The stock
weighted clock inequality, upper law, rates and constants are unchanged. -/
namespace ColdStartV13.V0808DirectT4ClockPriceAE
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
open ColdStartV13.V0808DirectT4ClockAELower
  (bump_of_ae envelope_same_ae block_same_ae selected_same_ae local_jet_same_ae bessel_inputs_same_slices)
open ColdStartV13.VisitDerivativeBump (bumpLaw_integral bumpLaw_subprobability)
open ColdStartV13.VisitDerivativeWindowBudget (coordinate_window_jensen)
open ColdStartV13.VisitAdjointRootGrowth (augmented_root_polynomial)
open ColdStartV13.VisitClockPositionEnvelope (clock_position_envelope_of_polynomial)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitClockPositionInput (relative_joint_likelihood_tilt)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitActualClockPositionPricing (actual_clock_augmented_position_price)
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16

theorem actual (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {c a v β : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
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
    (hDN : ∀ x i, ‖fderiv ℝ N x (std i)‖ ≤ D*(1+‖x‖)^n)
    (G₀ : ℝ→S→ℝ) :
    let μ := ν ⊗ₘ κhi
    let t := ouPrecisionClock c v
    let U := relativeJointLog κ A β
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-t p)*β))
    let M := hNRoot J hJ N
    let f := fun z : S => upperPositionScore U z.1 z.2
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let _w := fun p => momScore (G p)
    (∀ z, q z = ENNReal.ofReal (R z.1*(stdDensity z.2*Real.exp (U z.1 z.2)))) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) →
    (G =ᵐ[volume.restrict (Icc a (a+1))] G₀) →
    let w₀ := fun p=>momScore (G₀ p)
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G₀ p)) →
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w₀ p)) →
    Measurable (fun q : ℝ×S => w₀ q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w₀ q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w₀ q.1)) q.2) →
    (∀ p ∈ Icc a (a+1), ∀ z : S, ‖w₀ p z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (w₀ p) z‖≤D*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ (w₀ p)) z‖≤D*(1+‖z‖)^n) →
    let H := fun y : S=>hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w₀ c a v χ y.2 y.1))+
      localClockJet w₀ c a v χ y.1 y.2
    Integrable H μ ∧ (∫ y,H y ∂μ) ≤
      (4*v^2)*((∫ y, ‖wh y‖^2 ∂μ)+4*v^2*(∫ y, ‖f y‖^2 ∂μ)) := by
  intro μ t U G M f wh w hDen hU hScore hSame w₀ hG hW h0 h1 h2 hWG H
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
    funext fun z => weighted_momScore_eq κ A β M z (hU.differentiable (by decide) z)
  rw [he] at hSw hLw
  obtain ⟨hQI,hNorm,hDif,hKer,hInt,hHχ,hQχ⟩ :=
    bessel_inputs_same_slices μ hMoment hc₀ hc₁ ha hv χ hχM hχ M hM G G₀ hSame hG
      n n hCM hD hMG hW h0 h1 h2 hWG
  let B := bumpLaw a χ
  have hSameW : w=ᵐ[B] w₀ := (bump_of_ae a χ hSame).mono (fun _ hp=>congrArg momScore hp)
  have hGae : ∀ᵐ p ∂ρ,ContDiff ℝ 2 (G p) := by
    filter_upwards [hr,hSame] with p hp hEq
    rw [hEq]
    exact hG p hp
  have hWae : ∀ᵐ p ∂B,ContDiff ℝ 2 (w p) := by
    filter_upwards [VisitDerivativeBump.bumpLaw_supported a χ,hSameW] with p hp hEq
    rw [hEq]
    exact hW p hp
  have hEnv₀ (y : S) : positionEnvelope (B.prod Γ) (retainedBlock w₀ c v y.2) y.1 := by
    refine clock_position_envelope_of_polynomial w₀ hc₀ hc₁ ha hv χ (fun p => (hχ p).2)
      hW h1 h2 y.1 y.2 (s:=Metric.ball y.1 1) (Metric.ball_mem_nhds _ zero_lt_one)
      (C:=D*(2+‖y.1‖)^n) (by positivity) n ?_
    intro x hx p hp o
    obtain ⟨_,h1',h2'⟩ := hWG p hp (x,o)
    exact ⟨h1'.trans (local_polynomial D hD n y.1 x o hx),h2'.trans (local_polynomial D hD n y.1 x o hx)⟩
  have hEnv (y : S) : positionEnvelope (B.prod Γ) (retainedBlock w c v y.2) y.1 :=
    envelope_same_ae _ _ _ _ (block_same_ae w₀ w c a v χ y.2 hSameW.symm) (hEnv₀ y)
  have hUD (o : X) : Differentiable ℝ (fun x => U x o) :=
    (hU.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const o))
  have hScoreAE : ∀ᵐ p ∂ρ,ContDiff ℝ 2 (G p) ∧
      StronglyMeasurable (fun z : S=>M z.1 (w p z)) := by
    filter_upwards [hGae,hr,hSame] with p hp hP he
    refine ⟨hp,?_⟩
    have hw : w p=w₀ p := congrArg momScore he
    rw [hw]
    exact ((hM.comp continuous_fst).clm_apply (hW p hP).continuous).stronglyMeasurable
  have hPaid := actual_clock_augmented_position_price ν κ κhi hc₀ hc₁ ha hv hβ₀ hβ hHi
    J A hJ hPSD N hN χ hχM hχ (.of_forall hUD) hSw hLw hSf hLf hFe hScoreAE
    (hr.mono fun p hp=>hDE (t p) (shifted_ou_time_and_noise hc₀ hc₁ ha hp hv).1)
    hQI hWae (.of_forall hEnv) hNorm hDif hKer hInt hHχ hQχ
  have hOp (o : X) : selectedBlock w c a v χ o=selectedBlock w₀ c a v χ o :=
    selected_same_ae w w₀ c a v χ hSameW o
  have hJet (x o : X) : localClockJet w c a v χ x o=localClockJet w₀ c a v χ x o :=
    local_jet_same_ae w w₀ c a v χ hSameW x o
  have hB : IsFiniteMeasure B := (bumpLaw_subprobability a χ (fun p=>(hχ p).2)).1
  let : IsFiniteMeasure B := hB
  have hJensen := (coordinate_window_jensen μ B
    (bumpLaw_subprobability a χ (fun p=>(hχ p).2)).2
    (fun k p=>windowDerivative (marks M w) c v p k) hKer).1
  have hClock (y : S) :
      (∑ k : Mark×I,(∫ p,windowDerivative (marks M w) c v p k y ∂B)^2)=H y := by
    simp_rw [show B=bumpLaw a χ from rfl,bumpLaw_integral a χ _ hχM (fun p=>(hχ p).1)]
    simpa only [H,hOp,hJet] using (selected_mark_clock_exact M w c a v χ hχM hχ
      y.1 y.2 hWae (hEnv y))
  have hPaid' :
      (∫ y : S,hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w c a v χ y.2 y.1))+
        localClockJet w c a v χ y.1 y.2 ∂μ) ≤
      (4*v^2)*((∫ y,‖wh y‖^2 ∂μ)+4*v^2*(∫ y,‖f y‖^2 ∂μ)) := hPaid
  simp only [hOp,hJet] at hPaid'
  exact ⟨hJensen.congr (ae_of_all _ hClock),hPaid'⟩

end
end ColdStartV13.V0808DirectT4ClockPriceAE
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPriceAE.actual
#print axioms ColdStartV13.V0808DirectT4ClockPriceAE.actual
