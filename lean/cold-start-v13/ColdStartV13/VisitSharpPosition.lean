import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.TwoNoiseScoreLaws

/-! A canonical Borel position score on the retained-history precision tape.
Momentum is observed before forming the conditional position heat kernel;
the physical position and past length coordinates are unchanged. -/
namespace ColdStartV13.VisitSharpPosition
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.SourcePhaseRetained
open ColdStartV13.TwoNoiseScoreProjection
open scoped ENNReal
noncomputable section

variable {d p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)

/-- The unsmoothed position prior paired with the lower-precision momentum.
This is defined as a kernel jointly in previous history, physical length and
analysis precision. -/
def prepared (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel (HistoryLength j × ℝ) S :=
  parameterMap ((((parameterRetained F n ξ j).map Prod.swap).comap Prod.fst measurable_fst) ×ₖ
    Kernel.const _ (stdGaussian X))
    (fun z => preheatLate (max 10 z.1.2)⁻¹ z.2)
    (by unfold preheatLate latePhase; fun_prop)

instance prepared_markov (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (prepared F n ξ j) := by
  let : IsMarkovKernel ((parameterRetained F n ξ j).map Prod.swap) :=
    Kernel.IsMarkovKernel.map _ measurable_swap
  unfold prepared
  infer_instance

theorem prepared_apply (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (a : HistoryLength j) {r : ℝ} (hr : 10 ≤ r) :
    prepared F n ξ j (a,r) =
      (((retainedPrior (preNoiseKernel F n ξ j a) ξ).map Prod.swap).prod
        (stdGaussian X)).map (preheatLate r⁻¹) := by
  unfold prepared
  rw [parameterMap_apply, Kernel.prod_apply, Kernel.comap_apply,
    Kernel.map_apply _ measurable_swap, Kernel.const_apply, parameterRetained_apply]
  simp only [max_eq_right hr]

/-- Lower-precision positional score at a noninitial physical step. -/
def later (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) (V : X → ℝ)
    (w : (HistoryLength j × ℝ) × S) : X :=
  parameterHeatScore (prepared F n ξ j).condKernel
    (fun a : (HistoryLength j × ℝ) × X => (a.1.1.2/2)^2)
    ((w.1,w.2.2),w.2.1) + gradient V w.2.1

theorem later_measurable (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) : Measurable (later F n ξ j V) := by
  have hG : Measurable (gradient V) := by
    change Measurable ((toDual ℝ X).symm ∘ fderiv ℝ V)
    exact (toDual ℝ X).symm.continuous.measurable.comp
      (hV.continuous_fderiv (by norm_num)).measurable
  have hS := parameterHeatScore_measurable (prepared F n ξ j).condKernel
    (v := fun a : (HistoryLength j × ℝ) × X => (a.1.1.2/2)^2) (by fun_prop)
  exact (hS.comp (by fun_prop)).add (hG.comp (measurable_fst.comp measurable_snd))

/-- The Gaussian seed has positional score ∇V−X. Subsequent incoming stages
use exactly the appended physical length in their history. -/
def mark (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (V : X → ℝ) :
    ∀ j : ℕ, (Fin j → ℝ) × (ℝ × S) → X
  | 0,w => gradient V w.2.2.1-w.2.2.1
  | j+1,w => later F n ξ j V
      ((((fun i : Fin j => w.1 i.castSucc),w.1 (Fin.last j)),w.2.1),w.2.2)

theorem mark_measurable (F : Frame p q L X) (n : ℕ) (ξ : ℝ)
    {V : X → ℝ} (hV : ContDiff ℝ 1 V) (j : ℕ) : Measurable (mark F n ξ V j) := by
  cases j with
  | zero =>
    have hG : Continuous (gradient V) := by
      change Continuous ((toDual ℝ X).symm ∘ fderiv ℝ V)
      exact (toDual ℝ X).symm.continuous.comp (hV.continuous_fderiv (by norm_num))
    exact (hG.measurable.comp (by fun_prop)).sub (by fun_prop)
  | succ j =>
    exact (later_measurable F n ξ j hV).comp (by fun_prop)

end
end ColdStartV13.VisitSharpPosition

#print axioms ColdStartV13.VisitSharpPosition.prepared_apply
#print axioms ColdStartV13.VisitSharpPosition.mark_measurable
