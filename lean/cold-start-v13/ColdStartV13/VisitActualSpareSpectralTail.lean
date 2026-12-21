import ColdStartV13.VisitPhysicalSpectralPrice
import ColdStartV13.VisitSpectralTailConsumer

/-! Actual conditional operator-norm fourth tail for the manuscript
shifted-precision spare observation.  The event depends only on the
observed upper row and on the verified physical precision average. -/
namespace ColdStartV13.VisitActualSpareSpectralTail
open MeasureTheory ProbabilityTheory Set Filter Finset Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitPhysicalMomentumLower
open ColdStartV13.VisitPhysicalSpectralPrice ColdStartV13.VisitSpectralTailConsumer ColdStartV13.VisitPhysicalTrace
open ColdStartV13.VisitSpectralClockBudget ColdStartV13.VisitSpectralEvent
open ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitRegularizedKlein
open ColdStartV13.VisitMatrixTraceBudget ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.VisitClockMatrixTest ColdStartV13.VisitClockPayoffFubini
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem actual_spare_spectral_fourth (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c a u v : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/128) (ha : 10 ≤ a)
    (hu : a ≤ u) (huv : u < v) (hLen : u-a ≤ 1) (hd : 0 < dimension I)
    {b : ℝ} (hb : 2*v ≤ b) :
    let T := physicalClockOperator μ χ c a u v
    let ν := physicalMomentumLaw μ c v
    (∫⁻ x in {x | b < ‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂ν) ≤
      ENNReal.ofReal (8*dimension I*exp (-(b-1)/(4*v^2))*(b^4+24*(4*v^2)^4)) := by
  let T := physicalClockOperator μ χ c a u v
  let ν := physicalMomentumLaw μ c v
  let F := physicalClockT μ χ c a u v
  let ζ := volume.restrict (Icc a u)
  let Γ := stdGaussian (V I)
  have : IsProbabilityMeasure ν := by
    unfold ν physicalMomentumLaw
    have : IsProbabilityMeasure (scaledPrior μ c v) := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable (fun x : V I => absoluteGain c v • x) μ from by fun_prop)).mpr inferInstance
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hT : Measurable T := physicalClockOperator_measurable μ hχ c a u v
  have hShape (x : V I) := physicalClockOperator_shape μ χ hB hc₀ hc₁ ha hu huv hLen x
  have hLow (x y : V I) : -b*‖y‖^2 ≤ ⟪y,T x y⟫ :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)).trans ((hShape x).2 y)
  have hv : 0 < v := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hK := physicalClockMatrixKernel_integrable μ hχ hB hc₀ hc₁ ha hu huv
  have hKP : Integrable ((physicalClockMatrixKernel μ χ c v) ∘ exchange) (ν.prod (ζ.prod Γ)) :=
    ((exchange_preserving ζ ν Γ).integrable_comp_emb exchange.measurableEmbedding).mpr hK
  have hI : Integrable F ν := hKP.integral_prod_left
  have hValue (s : ℝ) (x : V I) :
      markFunctional (highMark s T x) (F x) = tr (T x*spectralThreshold s (T x)) := by
    rw [markFunctional_eq_trace]
    change tr (T x*toOperator (toCoordinates (spectralThreshold s (T x)))) = _
    rw [toOperator_toCoordinates]
  have hIF (s : ℝ) : Integrable (fun x => tr (T x*spectralThreshold s (T x))) ν := by
    let B := fun x => markFunctional (highMark s T x)
    have hBStrong : StronglyMeasurable B :=
      markFunctional_continuous.comp_stronglyMeasurable (highMark_stronglyMeasurable s hT)
    let M := (Fintype.card I:ℝ)^2*√(Fintype.card I:ℝ)
    have hIB : Integrable (fun x => B x (F x)) ν := by
      refine (hI.norm.const_mul M).mono' ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
        hI.aestronglyMeasurable hBStrong.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      change ‖B x (F x)‖ ≤ M*‖F x‖
      refine ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (markFunctional_norm (highMark s T x)).trans
        (mul_le_mul_of_nonneg_left (thresholdCoordinates_norm s (T x)) (sq_nonneg _))
    exact hIB.congr (ae_of_all _ (hValue s))
  have hPrice (s : ℝ) (_hs : b ≤ s) :
      let m := meanTrace ν (highMark s T)
      0 < m → (∫ x, tr (T x*spectralThreshold s (T x)) ∂ν) ≤ m+(4*v^2)*m*log (dimension I/m) := by
    let f := highMark s T
    intro m hm
    have hf := highMark_stronglyMeasurable s hT
    have hF (x : V I) : ‖f x‖ ≤ √(Fintype.card I:ℝ) := thresholdCoordinates_norm s (T x)
    have hPSD (x : V I) := thresholdCoordinates_psd s (T x)
    have hP := physicalMomentumWindowPrice μ hχ hB hc₀ hc₁ ha hu huv hLen hf hF hPSD hd hm
    have hS := physicalClockT_pairing μ hχ hB hc₀ hc₁ ha hu huv hf hF
    change (∫ x, markFunctional (highMark s T x) (F x) ∂ν) = _ at hS
    simp_rw [hValue s] at hS
    rw [hS]
    exact hP
  exact true_operator_truncated_fourth ν hT hb0 (by positivity : 0 < 4*v^2) hd
    (fun x => (hShape x).1) hLow (fun s _ => hIF s) hPrice

end
end ColdStartV13.VisitActualSpareSpectralTail

open ColdStartV13.VisitActualSpareSpectralTail
#print axioms actual_spare_spectral_fourth
