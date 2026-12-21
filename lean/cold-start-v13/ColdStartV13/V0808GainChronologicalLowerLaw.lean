import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.VisitParametricRetainedMap

/-! Re-observation from the genuine high same-side law, at the native
clock. This recovers the exact original lower conditional law for
every retained side, not just its conditional likelihood. It allows
the signed integral to be averaged before the absolute value. -/
namespace ColdStartV13.V0808GainChronologicalLowerLaw
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalSourceKernels (sourceSpareKernel sourceSpareKernel_markov)
open ColdStartV13.V0808GainConditionalHaar.SideFibres (sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.V0808InitialSideFrame (gain)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitRetainedOUProjection (retainedLower retainedRead)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.VisitParametricRetainedMap (retainingMap retainingMap_apply noisy_retainingMap_law)
open private low_law from ColdStartV13.V0808GainNativeWindowPrice
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n
local notation "A" => ArraySpace n d

def atSide (K : Kernel S X) (c : ℝ) (m : S→X) (a : A) (p : ℝ) : Kernel X X :=
  (sideSpareKernel (sourceSpareKernel K (fun _=>c) m p)).comap (Prod.mk a) measurable_prodMk_left

theorem markov (K : Kernel S X) [IsMarkovKernel K] (c : ℝ) (m : S→X) (hm : Measurable m)
    (a : A) (p : ℝ) : IsMarkovKernel (atSide K c m a p) := by
  let : IsMarkovKernel (sourceSpareKernel K (fun _=>c) m p) :=
    sourceSpareKernel_markov K measurable_const hm p
  let : IsMarkovKernel (sideSpareKernel (sourceSpareKernel K (fun _=>c) m p)) :=
    sideSpareKernel_markov _
  unfold atSide
  infer_instance

theorem lower (ν : Measure X) [IsProbabilityMeasure ν]
    (K : Kernel S X) [IsMarkovKernel K] (m : S→X) (hm : Measurable m)
    {c p v : ℝ} (hc : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (hpv : p<v) (a : A) :
    retainedLower (ν ⊗ₘ atSide K c m a v) (time (gain c) v p)=ν ⊗ₘ atSide K c m a p := by
  let Q := atSide K c m a v
  let Q₀ := atSide K c m a p
  let t := ouPrecisionClock c v p
  let F : X×(X×X)→X := fun z=>observedPair t z.2
  let J := Q.prod (Kernel.const X (stdGaussian X))
  let : IsMarkovKernel Q := markov K c m hm a v
  let : IsMarkovKernel Q₀ := markov K c m hm a p
  have hF : Measurable F := by
    unfold F observedPair
    fun_prop
  have hClock := V0808GainChronologicalRegularLog.clock_eq c (hp.trans hpv.le) hp
  rw [hClock]
  change ((ν ⊗ₘ Q).prod (stdGaussian X)).map
    (fun z=> (z.1.1,F (z.1.1,(z.1.2,z.2))))=ν ⊗ₘ Q₀
  rw [noisy_retainingMap_law ν Q (stdGaussian X) hF]
  congr 1
  change retainingMap J F=Q₀
  ext x U hU
  rw [retainingMap_apply J hF,Kernel.prod_apply,Kernel.const_apply]
  have h := low_law K m hm hc hc₁ hp hpv a x
  change Q₀ x=((Q x).prod (stdGaussian X)).map (observedPair t) at h
  rw [h]

end
end ColdStartV13.V0808GainChronologicalLowerLaw
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLowerLaw.lower
