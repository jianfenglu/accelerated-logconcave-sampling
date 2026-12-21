import ColdStartV13.VisitSpectralClockBudget
import ColdStartV13.VisitOperatorTail

/-! The last spectral-tail consumer: the high-rank projection payoff
implies the exact conditional operator-norm fourth-moment bound. -/
namespace ColdStartV13.VisitSpectralTailConsumer

open MeasureTheory ProbabilityTheory Set Finset Real InnerProductSpace
open ColdStartV13.VisitSpectralEvent ColdStartV13.VisitSpectralClockBudget
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixTraceBudget
open ColdStartV13.VisitMatrixEntropyEndpoints ColdStartV13.VisitRegularizedKlein
open ColdStartV13.VisitOperatorTail
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Ops" I:max => ((Vec I) →L[ℝ] Vec I)
variable [MeasurableSpace (Ops I)] [BorelSpace (Ops I)]

theorem true_spectral_price_rank (ν : Measure (Vec I)) [IsProbabilityMeasure ν]
    {T : Vec I → Ops I} (hT : Measurable T) {b : ℝ} (hb : 0 ≤ b)
    (hSym : ∀ x, (T x).IsSymmetric)
    (hLow : ∀ x y, -b*‖y‖^2 ≤ ⟪y,T x y⟫)
    (hI : Integrable (fun x => tr (T x*spectralThreshold b (T x))) ν) :
    let m := meanTrace ν (highMark b T)
    0 ≤ m ∧ ν {x | b < ‖T x‖} ≤ ENNReal.ofReal m ∧
      b*m ≤ ∫ x, tr (T x*spectralThreshold b (T x)) ∂ν := by
  let f := highMark b T
  let m := meanTrace ν f
  have hf := highMark_stronglyMeasurable b hT
  have hB (x : Vec I) : ‖f x‖ ≤ √(Fintype.card I:ℝ) := thresholdCoordinates_norm b (T x)
  have hPSD (x : Vec I) := thresholdCoordinates_psd b (T x)
  have hF : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hB)
  have hRankI : Integrable (fun x => traceCLM (f x)) ν := traceCLM.integrable_comp hF
  have hRef (x : Vec I) : traceCLM (f x) = tr (spectralThreshold b (T x)) := by
    rw [traceCLM_apply]
    change tr (toOperator (toCoordinates (spectralThreshold b (T x)))) = _
    rw [toOperator_toCoordinates]
  refine ⟨meanTrace_nonneg ν f hPSD,?_,?_⟩
  · have hh := true_spectral_norm_tail_le_rank ν hT b hb hSym hLow
    have he : ENNReal.ofReal (ν.real {x | b < ‖T x‖}) = ν {x | b < ‖T x‖} := by
      rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [←he]
    exact ENNReal.ofReal_le_ofReal hh
  · have hh := integral_mono (hRankI.const_mul b) hI (fun x => by
      change b*traceCLM (f x) ≤ tr (T x*spectralThreshold b (T x))
      rw [hRef]
      exact symmetric_threshold_payoff b (T x) (hSym x))
    change (∫ x, b*traceCLM (f x) ∂ν) ≤ _ at hh
    rwa [integral_const_mul] at hh

theorem true_operator_truncated_fourth (ν : Measure (Vec I)) [IsProbabilityMeasure ν]
    {T : Vec I → Ops I} (hT : Measurable T) {b₀ k : ℝ} (hb₀ : 0 ≤ b₀)
    (hk : 0 < k) (hd : 0 < dimension I)
    (hSym : ∀ x, (T x).IsSymmetric)
    (hLow : ∀ x y, -b₀*‖y‖^2 ≤ ⟪y,T x y⟫)
    (hI : ∀ b, b₀ ≤ b → Integrable (fun x => tr (T x*spectralThreshold b (T x))) ν)
    (hPrice : ∀ b, b₀ ≤ b →
      let m := meanTrace ν (highMark b T)
      0 < m → (∫ x, tr (T x*spectralThreshold b (T x)) ∂ν) ≤ m+k*m*log (dimension I/m)) :
    (∫⁻ x in {x | b₀ < ‖T x‖}, ENNReal.ofReal (‖T x‖^4) ∂ν) ≤
      ENNReal.ofReal (8*dimension I*exp (-(b₀-1)/k)*(b₀^4+24*k^4)) := by
  refine spectral_truncated_fourth ν (fun x => ‖T x‖) hT.norm hd hk ?_
  intro b hb
  let m := meanTrace ν (highMark b T)
  have ht := true_spectral_price_rank ν hT (hb₀.trans hb) hSym
    (fun x y => (mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)).trans (hLow x y)) (hI b hb)
  refine ⟨m,ht.1,ht.2.1,fun hm => ht.2.2.trans (hPrice b hb hm)⟩

end
end ColdStartV13.VisitSpectralTailConsumer

open ColdStartV13.VisitSpectralTailConsumer
#print axioms true_spectral_price_rank
#print axioms true_operator_truncated_fourth
