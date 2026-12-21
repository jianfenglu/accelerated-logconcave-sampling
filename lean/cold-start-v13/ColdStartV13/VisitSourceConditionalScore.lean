import ColdStartV13.VisitPhysicalSourceKernels
import ColdStartV13.VisitPhysicalRetainedClock
import ColdStartV13.VisitPhysicalGlobalAdjointTail
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Fully canonical retained-source consumer for the Appendix B
tail term. The score hypotheses belong to the full physical upper
measurement law; the conditional priors, upper row laws, and tested
operators are generated from the given retained/latent source. -/
namespace ColdStartV13.VisitSourceConditionalScore
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitPhysicalRetainedClock
open ColdStartV13.VisitPhysicalGlobalAdjointTail ColdStartV13.VisitSpectralTailDecay
open ColdStartV13.VisitPhysicalMomentumLower ColdStartV13.VisitInterpolatedMomentumLower
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitMatrixEntropyEndpoints
noncomputable section
variable {A I : Type*} [MeasurableSpace A] [Fintype I] [DecidableEq I]
local notation "X" => (V I)
local notation "Γ" => (stdGaussian X)
variable [MeasurableSpace (V I →L[ℝ] V I)] [BorelSpace (V I →L[ℝ] V I)]

def sourceSpareUpper (source : Measure (A×X)) (c : A → ℝ) (m : A → X) (v : ℝ) : Measure (A×X) :=
  (source.prod Γ).map (fun z => (z.1.1,sourceSpareRow (c z.1.1) v (m z.1.1) (z.1.2,z.2)))

def sourceInterpolatedUpper (source : Measure (A×X)) (k h : A → ℝ) (v : ℝ) : Measure (A×X) :=
  (source.prod Γ).map (fun z => (z.1.1,interpolatedRow (k z.1.1) (h z.1.1) v (z.1.2,z.2)))

theorem source_spare_global_adjoint (source : Measure (A×X)) [IsProbabilityMeasure source]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {c : A → ℝ} (hc : Measurable c) (hcB : ∀ᵐ y ∂source.fst, 0 ≤ c y ∧ c y ≤ 1/128)
    {m : A → X} (hm : Measurable m)
    {a l v L C : ℝ} (ha : 10 ≤ a) (hal : a ≤ l) (hlv : l < v) (hlen : l-a ≤ 1)
    (hd : 0 < dimension I) (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L)
    (hvl : log v ≤ L) (u : A×X → X) (j : A → X)
    (hu : MemLp u 4 (sourceSpareUpper source c m v))
    (hw : MemLp (fun q => u q-j q.1) 4 (sourceSpareUpper source c m v))
    (hMoment : (∫ q, ‖u q-j q.1‖^4 ∂sourceSpareUpper source c m v) ≤ (2:ℝ)^(L*C)) :
    let T := fun q : A×X => physicalClockOperator (sourceSparePrior source.condKernel c m q.1) χ (c q.1) a l v q.2
    let b := threshold (C+8) L v
    (∫ q, ‖T q‖^2*‖u q‖^2 ∂sourceSpareUpper source c m v) ≤
      (b^2+2)*(∫ q, ‖u q‖^2 ∂sourceSpareUpper source c m v)+8*(2:ℝ)^(-4*L) := by
  let ν := source.fst
  let J := sourceSparePrior source.condKernel c m
  let K := sourceSpareKernel source.condKernel c m v
  let : IsMarkovKernel J := sourceSparePrior_markov source.condKernel hc hm
  let : IsMarkovKernel K := sourceSpareKernel_markov source.condKernel hc hm v
  let : ∀ y, IsProbabilityMeasure (J y) := fun _ => inferInstance
  have hA : sourceSpareUpper source c m v = ν ⊗ₘ K := by
    simpa only [ν,K,sourceSpareUpper,source.disintegrate source.condKernel] using
      sourceSpareJoint_eq source.fst source.condKernel hc hm v
  have hF : ∀ᵐ y ∂ν, K y = VisitMomentumRegression.physicalMomentumLaw (J y) (c y) v := by
    filter_upwards [hcB] with y hy
    exact sourceSpareKernel_apply source.condKernel hc hm v y (hy.2.trans_lt (by norm_num))
  rw [hA] at hu hw hMoment ⊢
  exact actual_spare_global_score_multiplier ν K J χ hχ hχB c hcB
    ha hal hlv hlen hd hL hC hdl hvl hF (physical_averaged_norm_measurable J hc hχ a l v) u j hu hw hMoment

theorem source_interpolated_global_adjoint (source : Measure (A×X)) [IsProbabilityMeasure source]
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hχB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h)
    (hkB : ∀ᵐ y ∂source.fst, 0 ≤ k y ∧ k y ≤ 128/127)
    {a l v L C : ℝ} (hhB : ∀ᵐ y ∂source.fst, 0 ≤ h y ∧ h y ≤ 1/10 ∧ h y*(v+2) ≤ 3/2)
    (ha : 10 ≤ a) (hal : a ≤ l) (hlv : l < v) (hlen : l-a ≤ 1)
    (hd : 0 < dimension I) (hL : 1 ≤ L) (hC : 0 ≤ C) (hdl : log (dimension I) ≤ L)
    (hvl : log v ≤ L) (u : A×X → X) (j : A → X)
    (hu : MemLp u 4 (sourceInterpolatedUpper source k h v))
    (hw : MemLp (fun q => u q-j q.1) 4 (sourceInterpolatedUpper source k h v))
    (hMoment : (∫ q, ‖u q-j q.1‖^4 ∂sourceInterpolatedUpper source k h v) ≤ (2:ℝ)^(L*C)) :
    let T := fun q : A×X => interpolatedClockOperator (source.condKernel q.1) χ (k q.1) (h q.1) a l v q.2
    let b := threshold (C+8) L v
    (∫ q, ‖T q‖^2*‖u q‖^2 ∂sourceInterpolatedUpper source k h v) ≤
      (b^2+2)*(∫ q, ‖u q‖^2 ∂sourceInterpolatedUpper source k h v)+8*(2:ℝ)^(-4*L) := by
  let ν := source.fst
  let K := sourceInterpolateKernel source.condKernel k h v
  let : IsMarkovKernel K := sourceInterpolateKernel_markov source.condKernel hk hh v
  let : ∀ y, IsProbabilityMeasure (source.condKernel y) := fun _ => inferInstance
  have hA : sourceInterpolatedUpper source k h v = ν ⊗ₘ K := by
    simpa only [ν,K,sourceInterpolatedUpper,source.disintegrate source.condKernel] using
      sourceInterpolateJoint_eq source.fst source.condKernel hk hh v
  have hF : ∀ᵐ y ∂ν, K y = interpolatedLaw (source.condKernel y) (k y) (h y) v :=
    ae_of_all _ (sourceInterpolateKernel_apply source.condKernel hk hh v)
  rw [hA] at hu hw hMoment ⊢
  exact actual_interpolated_global_score_multiplier ν K source.condKernel χ hχ hχB k h hkB hhB
    ha hal hlv hlen hd hL hC hdl hvl hF
    (interpolated_averaged_norm_measurable source.condKernel hk hh hχ a l v) u j hu hw hMoment

end
end ColdStartV13.VisitSourceConditionalScore
open ColdStartV13.VisitSourceConditionalScore
#print axioms source_spare_global_adjoint
#print axioms source_interpolated_global_adjoint
