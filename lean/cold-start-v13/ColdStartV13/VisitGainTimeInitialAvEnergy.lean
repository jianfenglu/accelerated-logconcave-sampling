import ColdStartV13.VisitInitialEntropyLagPrice

/-! Endpoint L² estimates at the genuine sampled length, for the
individual native initial lag and clock velocity (not only their
already priced product). The actual length primitive pays one
survival integral of the original table, before the later time window. -/
namespace ColdStartV13.VisitGainTimeInitialAvEnergy
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitInitialEntropyActualAverage
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.VisitTerminalCharts (clip)
open ColdStartV13.VisitCoefficientWeightedTable (billRows)
open ColdStartV13.VisitPrecisionAverage
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def cap (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)

def polynomial (C : Data d) : ℝ≥0∞ :=
  1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*pricePolynomial C.q⁻¹

def budget (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

theorem pair (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (K₀ : ℝ≥0∞)
    (hzero : ∀ (x : X) (p : ℝ),10≤p →
      scoreEnergy C t Λ ζ 0 x p≤K₀ ∧ deltaEnergy C t Λ ζ 0 x p≤K₀) :
    actualAvg C step Λ (scoreEnergy C t Λ ζ)≤2*K₀+cap C*bill C step Λ ν Ipos ∧
    actualAvg C step Λ (deltaEnergy C t Λ ζ)≤2*K₀+cap C*bill C step Λ ν Ipos := by
  constructor
  · apply actual_majorant C step ht u Λ ν hKL Ipos ζ (scoreEnergy C t Λ ζ) K₀ (cap C)
    intro s hs x hx p hp
    have h := VisitCoefficientInitialEndpoint.score C ht u Λ x hx ζ hs hp.1.le
    have hP : p≤endPoint C.L+6 := by linarith only [hp.2]
    exact h.trans (add_le_add (mul_le_mul' le_rfl (hzero x p hp.1.le).1)
      (absorb C hs _ (VisitCoefficientInitialPricePolynomial.score_le C (p:=p) hP) _))
  · apply actual_majorant C step ht u Λ ν hKL Ipos ζ (deltaEnergy C t Λ ζ) K₀ (cap C)
    intro s hs x hx p hp
    have h := VisitCoefficientInitialEndpoint.delta C ht u Λ x hx ζ hs hp.1.le
    exact h.trans (add_le_add (mul_le_mul' le_rfl (hzero x p hp.1.le).2)
      (absorb C hs _ (VisitCoefficientInitialPricePolynomial.delta_le C) _))

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
      ∀ (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],
        klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let B := ENNReal.ofReal C.a*polynomial C*budget C step Λ ν Ipos
    actualAvg C step Λ (scoreEnergy C t Λ ζ)≤B ∧
    actualAvg C step Λ (deltaEnergy C t Λ ζ)≤B := by
  obtain ⟨J,hJ⟩ := VisitCoefficientInitialFitOrigin.zero_origin
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i j step t ht u Λ hΛ ν hν hKL Ipos ζ B
  have hn := VisitCoefficientActualInitialOrigin.native C i j J
    ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  let K₀ := ENNReal.ofReal ((base C)⁻¹^4)
  obtain ⟨hS,hD⟩ := pair C step ht u Λ ν hKL Ipos ζ K₀ (hJ C hn i j ht Λ ζ)
  have hE := VisitCoefficientZeroOriginAbsorption.manuscript C (C.maximum step Λ) Ipos
    (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)) (excess Λ ν)
  have hε := VisitCoefficientInitialFitOrigin.actual_epsilon C
  have hNN : 0≤(base C)⁻¹ := by unfold base; positivity
  have hFloor : ENNReal.ofReal ((base C)⁻¹^2)=ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 :=
    (ENNReal.ofReal_pow hNN 2).trans
      (congrArg (fun ε : ℝ=>ENNReal.ofReal ε^2) hε.symm)
  rw [hFloor] at hE
  have hB : 2*K₀+cap C*bill C step Λ ν Ipos≤B := by
    change 2*K₀+cap C*(pricePolynomial C.q⁻¹*budget C step Λ ν Ipos)≤_
    refine (add_le_add hE le_rfl).trans_eq ?_
    change ENNReal.ofReal C.a*budget C step Λ ν Ipos+
        ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
          (pricePolynomial C.q⁻¹*budget C step Λ ν Ipos)=
      ENNReal.ofReal C.a*(1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*
        pricePolynomial C.q⁻¹)*budget C step Λ ν Ipos
    rw [ENNReal.ofReal_mul (VisitCoefficientInitialPricePolynomial.poly_nonneg C)]
    ring
  exact ⟨hS.trans hB,hD.trans hB⟩

#print axioms pair
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialAvEnergy
