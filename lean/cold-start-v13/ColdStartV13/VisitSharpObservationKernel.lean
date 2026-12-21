import ColdStartV13.RandomLengthDisintegration
import ColdStartV13.VisitObservedPhaseWhite
import ColdStartV13.VisitSparePhysical
import ColdStartV13.VisitPrecisionFirstMoment

/-! A jointly measurable original history/precision observation law.
The position and the physical history are not resampled. -/
namespace ColdStartV13.VisitSharpObservationKernel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitSparePhysical ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)

def read (w : ℝ × (S × X)) : S :=
  observeMomentum (precisionGain w.1) (Real.sqrt (1-(precisionGain w.1)^2)) w.2

theorem read_measurable : Measurable (read (d := d)) := by
  unfold read observeMomentum precisionGain
  fun_prop

/-- Original retained-history phase, followed by an independent standard
momentum observation noise at the supplied analysis precision. -/
def observe (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Kernel ((Fin j → ℝ) × ℝ) S :=
  ((Kernel.deterministic Prod.snd measurable_snd) ×ₖ
    (((pastKernel F n ξ j).comap Prod.fst measurable_fst) ×ₖ
      Kernel.const _ (stdGaussian X))).map read

instance observeMarkov (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    IsMarkovKernel (observe F n ξ j) := by
  unfold observe
  exact Kernel.IsMarkovKernel.map _ read_measurable

theorem observe_apply (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (h : Fin j → ℝ) (r : ℝ) :
    observe F n ξ j (h,r) =
      momentumObservedLaw (pastKernel F n ξ j h) (precisionGain r)
        (Real.sqrt (1-(precisionGain r)^2)) := by
  unfold observe momentumObservedLaw
  rw [Kernel.map_apply _ read_measurable, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, Measure.dirac_prod]
  let P := (pastKernel F n ξ j h).prod (stdGaussian X)
  change (P.map (fun z => (r,z))).map read =
    P.map (observeMomentum (precisionGain r) (Real.sqrt (1-(precisionGain r)^2)))
  have hP : Measurable (fun z : S × X => (r,z)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map read_measurable hP]
  rfl

/-- The single law behind the bracket pairing, conditional on retained
history. Its first coordinate is exactly the source truncated exponential. -/
def bracketLaw (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (j : ℕ) :
    Kernel (Fin j → ℝ) (ℝ × S) :=
  (Kernel.const _ (bracketMeasure L₀)) ⊗ₖ observe F n ξ j

theorem bracketLaw_markov (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1 ≤ L₀)
    (j : ℕ) : IsMarkovKernel (bracketLaw F n ξ L₀ j) := by
  let : IsProbabilityMeasure (bracketMeasure L₀) :=
    VisitBracketProbability.bracket_probability hL
  unfold bracketLaw
  infer_instance

theorem bracketLaw_apply (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (j : ℕ)
    (h : Fin j → ℝ) :
    bracketLaw F n ξ L₀ j h =
      bracketMeasure L₀ ⊗ₘ (observe F n ξ j).comap (fun r => (h,r))
        (measurable_const.prodMk measurable_id) := by
  let : SFinite (bracketMeasure L₀) := by unfold bracketMeasure; infer_instance
  ext a ha
  rw [bracketLaw, Kernel.compProd_apply ha, Kernel.const_apply, Measure.compProd_apply ha]
  simp only [Kernel.comap_apply]

end
end ColdStartV13.VisitSharpObservationKernel

#print axioms ColdStartV13.VisitSharpObservationKernel.observe_apply
#print axioms ColdStartV13.VisitSharpObservationKernel.bracketLaw_apply
