import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.ScoreAlgebra
import ColdStartV13.VisitAdjointHilbertPair

/-! The sharp functional in Proposition (step), written on the retained
history. The signed pairing is an integral of the supplied score fields
on one precision-and-phase kernel. The theorem below pays for it from the
two score energies; identification and analytic estimates for the physical
scores are separate from this comparison. -/
namespace ColdStartV13.VisitCanonicalSharpPair
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.KineticActualHistoryAveraging ColdStartV13.KineticCanonicalFisherHistory
open ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.RandomLengthDisintegration
open ColdStartV13.GibbsCurvature
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d p : ℕ} {q L : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The actual Bochner pairing, including the selected precision if that
precision is part of the carrier `Ω`. -/
def pair (κ : ∀ j : ℕ, Kernel (Fin j → ℝ) Ω)
    (u z : ∀ j : ℕ, (Fin j → ℝ) × Ω → Space d) (j : ℕ) (h : Fin j → ℝ) : ℝ :=
  ∫ ω, ⟪u j (h, ω), z j (h, ω)⟫ ∂κ j h

theorem pair_measurable (κ : ∀ j : ℕ, Kernel (Fin j → ℝ) Ω)
    [∀ j, IsMarkovKernel (κ j)]
    (u z : ∀ j : ℕ, (Fin j → ℝ) × Ω → Space d)
    (hu : ∀ j, Measurable (u j)) (hz : ∀ j, Measurable (z j)) (j : ℕ) :
    Measurable (pair κ u z j) := by
  have hm : Measurable (fun w => ⟪u j w, z j w⟫) :=
    continuous_inner.measurable.comp ((hu j).prodMk (hz j))
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ j)).measurable

/-- The manuscript chooses the single absolute constant α after bounding
the precision-averaged momentum score by B times the conditional momentum entropy. -/
theorem scaled_pair_sq (μ : Measure Ω) (u z : Ω → Space d)
    (hu : MemLp u 2 μ) (hz : MemLp z 2 μ)
    {I K B α : ℝ} (hK : 0 ≤ K)
    (hI : (∫ ω, ‖u ω‖^2 ∂μ) ≤ I)
    (hZ : (∫ ω, ‖z ω‖^2 ∂μ) ≤ B*K)
    (hα : α^2*B ≤ 1/262144) :
    (α*(∫ ω, ⟪u ω, z ω⟫ ∂μ))^2 ≤ K*I/262144 := by
  let U := ∫ ω, ‖u ω‖^2 ∂μ
  let Z := ∫ ω, ‖z ω‖^2 ∂μ
  let C := ∫ ω, ⟪u ω, z ω⟫ ∂μ
  have hU0 : 0 ≤ U := integral_nonneg (fun _ => sq_nonneg _)
  have hZ0 : 0 ≤ Z := integral_nonneg (fun _ => sq_nonneg _)
  have h0 : 0 ≤ I := hU0.trans hI
  have hC : |C| ≤ Real.sqrt U*Real.sqrt Z :=
    (VisitAdjointHilbertPair.inner_pair_energy μ u z hu hz).2
  have hS : C^2 ≤ U*Z := by
    calc
      C^2 = |C|^2 := (sq_abs C).symm
      _ ≤ (Real.sqrt U*Real.sqrt Z)^2 := pow_le_pow_left₀ (abs_nonneg _) hC 2
      _ = U*Z := by rw [mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt hZ0]
  change (α*C)^2 ≤ K*I/262144
  calc
    (α*C)^2 = α^2*C^2 := mul_pow _ _ _
    _ ≤ α^2*(U*Z) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
    _ ≤ α^2*(I*(B*K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hI hZ hZ0 h0) (sq_nonneg _)
    _ = (α^2*B)*(K*I) := by ring
    _ ≤ (1/262144)*(K*I) := mul_le_mul_of_nonneg_right hα (mul_nonneg hK h0)
    _ = K*I/262144 := by ring

/-- This is H + R/2 − αC on the exact past-length
history used by the executable reduction. -/
def sharp (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (V : Space d → ℝ) (α : ℝ)
    (κ : ∀ j : ℕ, Kernel (Fin j → ℝ) Ω) (u z : ∀ j : ℕ, (Fin j → ℝ) × Ω → Space d)
    (j : ℕ) (h : Fin j → ℝ) : ℝ :=
  ScoreAlgebra.sharp (sourcePhaseEntropy F n ξ j (gibbs V) h).toReal
    (sourceRegularizer F n ξ V (1/32) j h) α (pair κ u z j h)

theorem sharp_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    {V : Space d → ℝ} (hV : ContDiff ℝ 1 V) [IsProbabilityMeasure (gibbs V)]
    (α : ℝ) (κ : ∀ j : ℕ, Kernel (Fin j → ℝ) Ω) [∀ j, IsMarkovKernel (κ j)]
    (u z : ∀ j : ℕ, (Fin j → ℝ) × Ω → Space d)
    (hu : ∀ j, Measurable (u j)) (hz : ∀ j, Measurable (z j)) (j : ℕ) :
    Measurable (sharp F n ξ V α κ u z j) := by
  have hr : Measurable (sourceRegularizer F n ξ V (1/32) j) := by
    unfold sourceRegularizer
    exact (measurable_const.mul (canonicalFisher_measurable F n ξ hV j)).add
      (measurable_const.mul (sourceMomentumEntropy_measurable F n ξ j (gibbs V)))
  unfold sharp ScoreAlgebra.sharp
  exact ((sourcePhaseEntropy_measurable F n ξ j (gibbs V)).ennreal_toReal.add
    (hr.div_const (2 : ℝ))).sub (measurable_const.mul (pair_measurable κ u z hu hz j))

/-- Both source-history comparison inequalities, once the two original score
norm estimates on the same law are supplied. In particular the momentum
entropy is not assumed nonnegative at the level of its difference of reals. -/
theorem sharp_comparisons (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (V : Space d → ℝ) [IsProbabilityMeasure (gibbs V)] {α B : ℝ}
    (hα : α^2*B ≤ 1/262144)
    (κ : ∀ j : ℕ, Kernel (Fin j → ℝ) Ω) (u z : ∀ j : ℕ, (Fin j → ℝ) × Ω → Space d)
    (j : ℕ) (h : Fin j → ℝ) (hFin : sourcePhaseEntropy F n ξ j (gibbs V) h ≠ ⊤)
    (hu : MemLp (fun w => u j (h,w)) 2 (κ j h))
    (hz : MemLp (fun w => z j (h,w)) 2 (κ j h))
    (hU : (∫ w, ‖u j (h,w)‖^2 ∂κ j h) ≤ canonicalFisher F n ξ V j h)
    (hZ : (∫ w, ‖z j (h,w)‖^2 ∂κ j h) ≤ B*sourceMomentumEntropy F n ξ j (gibbs V) h) :
    let Hx := sourcePositionEntropy F n ξ j (gibbs V) h
    let K := sourceMomentumEntropy F n ξ j (gibbs V) h
    let R := sourceRegularizer F n ξ V (1/32) j h
    (K+R)/4 ≤ sharp F n ξ V α κ u z j h-Hx ∧
      sharp F n ξ V α κ u z j h-Hx ≤ 2*(K+R) := by
  intro Hx K R
  let P := pastKernel F n ξ j h
  let : IsProbabilityMeasure P := (pastKernel_markov F n ξ j).isProbabilityMeasure h
  have hK : 0 ≤ K := by
    change 0 ≤ (klDiv P ((gibbs V).prod (stdGaussian (Space d)))).toReal -
      (klDiv P.fst (gibbs V)).toReal
    rw [← (phase_conditional_entropy_eq P (gibbs V) (stdGaussian (Space d)) hFin).2.2]
    exact ENNReal.toReal_nonneg
  have hR : canonicalFisher F n ξ V j h / 131072 ≤ R := by
    unfold R sourceRegularizer
    nlinarith only [mul_nonneg hξ hK]
  exact ScoreAlgebra.sharp_bounds rfl hK (canonicalFisher_nonneg F n ξ V j h) hR
    (scaled_pair_sq (κ j h) _ _ hu hz hK hU hZ hα)

end
end ColdStartV13.VisitCanonicalSharpPair

#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.pair
#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.pair_measurable
#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.scaled_pair_sq
#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.sharp
#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.sharp_measurable
#assert_standard_axioms ColdStartV13.VisitCanonicalSharpPair.sharp_comparisons
