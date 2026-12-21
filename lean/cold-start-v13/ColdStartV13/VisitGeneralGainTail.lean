import ColdStartV13.VisitGeneralGainPrice
import ColdStartV13.VisitActualSpareSpectralTail
import ColdStartV13.VisitSpectralTailDecay
namespace ColdStartV13.VisitGeneralGainTail
open ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainShape ColdStartV13.VisitGeneralGainPrice
open ColdStartV13.VisitGainFamilyObservation ColdStartV13.VisitSpectralTailDecay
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


theorem fourth (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {g dg χ : ℝ→ℝ} {a v σ η : ℝ} (C : Chart g dg a v σ η)
    (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1) (hd : 0<dimension I)
    {b : ℝ} (hb : v/η≤b) :
    let T := operator μ χ g a v
    let ν := gainLaw μ (g v)
    (∫⁻x in {x | b<‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂ν)≤
      ENNReal.ofReal (8*dimension I*exp (-(b-1)/(v^2/(2*σ)))*(b^4+24*(v^2/(2*σ))^4)) := by
  let T := operator μ χ g a v
  let ν := gainLaw μ (g v)
  let F := average μ χ g a v
  let ζ := volume.restrict (Icc a (a+1))
  let Γ := stdGaussian (V I)
  let : IsProbabilityMeasure ν := probability μ _
  have hT : Measurable T := operator_measurable μ hχ C.measurable a v
  have hShape (x : V I) := shape μ χ hB C x
  have hLow (x y : V I) : -b*‖y‖^2≤⟪y,T x y⟫ :=
    (mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)).trans ((hShape x).2 y)
  have hv : 0<v := by linarith [C.start,C.gap]
  have hη := C.positiveNoise
  have hσ := C.rate
  have hb0 := (div_nonneg hv.le hη.le).trans hb
  have hK := kernel_integrable μ hχ hB C
  have hKP : Integrable ((kernel μ χ g v) ∘ exchange) (ν.prod (ζ.prod Γ)) :=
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
      0 < m → (∫ x, tr (T x*spectralThreshold s (T x)) ∂ν) ≤ m+(v^2/(2*σ))*m*log (dimension I/m) := by
    let f := highMark s T
    intro m hm
    have hf := highMark_stronglyMeasurable s hT
    have hF (x : V I) : ‖f x‖ ≤ √(Fintype.card I:ℝ) := thresholdCoordinates_norm s (T x)
    have hPSD (x : V I) := thresholdCoordinates_psd s (T x)
    have hP := VisitGeneralGainPrice.price μ C hχ hB hf hF hPSD hd hm
    have hS := pairing μ hχ hB C hf hF
    change (∫ x, markFunctional (highMark s T x) (F x) ∂ν) = _ at hS
    simp_rw [hValue s] at hS
    rw [hS]
    exact hP
  exact true_operator_truncated_fourth ν hT hb0 (by positivity : 0 < v^2/(2*σ)) hd
    (fun x => (hShape x).1) hLow (fun s _ => hIF s) hPrice

theorem negligible (μ : Measure (V I)) [IsProbabilityMeasure μ]
    {g dg χ : ℝ→ℝ} {a v σ η C₀ L R : ℝ} (C : Chart g dg a v σ η)
    (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1) (hd : 0<dimension I)
    (hL : 1≤L) (hC : 0≤C₀) (hR : 10≤R) (hlogR : log R≤L) (hdL : log (dimension I)≤L)
    (hN : v/η≤2*R) (hS : v^2/(2*σ)≤4*R^2) :
    let b := threshold C₀ L R
    let T := operator μ χ g a v
    (∫⁻x in {x | b<‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂gainLaw μ (g v))≤
      ENNReal.ofReal ((2:ℝ)^(-L*C₀)) := by
  intro b T
  have h0 := spectral_tail_negligible_log hC hL hR hlogR hd hdL
  have hv : 0<v := by linarith [C.start,C.gap]
  have hσ := C.rate
  have hK : 0<v^2/(2*σ) := by positivity
  have hR0 : 0≤R := by linarith
  have hB2 : 2*R≤b := h0.1
  have hB1 : 1≤b := by linarith
  refine (fourth μ C hχ hB hd (hN.trans hB2)).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ h0.2))
  have he : -(b-1)/(v^2/(2*σ))≤ -(b-1)/(4*R^2) := by
    rw [neg_div,neg_div,neg_le_neg_iff]; exact div_le_div_of_nonneg_left (by linarith) hK hS
  gcongr
end
end ColdStartV13.VisitGeneralGainTail
#print axioms ColdStartV13.VisitGeneralGainTail.fourth
#print axioms ColdStartV13.VisitGeneralGainTail.negligible
