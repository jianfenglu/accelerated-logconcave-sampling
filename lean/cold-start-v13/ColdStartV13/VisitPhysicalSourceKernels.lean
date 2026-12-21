import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitSourceSpareFibreLaw
import ColdStartV13.VisitInterpolatedMomentumLaw

/-! Canonical conditional kernels from the two actual source reads:
disintegrate the latent source first, then append the independent
Gaussian exactly once. The kernel identities are pointwise, before
any integration or norm estimate. -/
namespace ColdStartV13.VisitPhysicalSourceKernels
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSpareReadNormalization ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitInterpolatedMomentumLaw
noncomputable section
variable {A I : Type*} [MeasurableSpace A] [Fintype I]
local notation "X" => (V I)
local notation "Γ" => (stdGaussian X)

def sourceSparePrior (K : Kernel A X) (c : A → ℝ) (m : A → X) : Kernel A X :=
  retainingMap K (fun q => retainedResidual (c q.1) (m q.1) q.2)

theorem sourceSparePrior_apply (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {m : A → X} (hm : Measurable m) (y : A) :
    sourceSparePrior K c m y = fixedRetainedPrior (K y) (c y) (m y) := by
  unfold sourceSparePrior fixedRetainedPrior
  rw [retainingMap_apply K (by unfold retainedResidual; fun_prop)]

theorem sourceSparePrior_markov (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {m : A → X} (hm : Measurable m) :
    IsMarkovKernel (sourceSparePrior K c m) :=
  retainingMap_markov K (by unfold retainedResidual; fun_prop)

theorem sourceSpareRow_measurable {c : A → ℝ} (hc : Measurable c)
    {m : A → X} (hm : Measurable m) (p : ℝ) :
    Measurable (fun q : A×(X×X) => sourceSpareRow (c q.1) p (m q.1) q.2) := by
  unfold sourceSpareRow retainedGain spareVariance
  fun_prop

def sourceSpareKernel (K : Kernel A X) (c : A → ℝ) (m : A → X) (p : ℝ) : Kernel A X :=
  retainingMap (K.prod (Kernel.const A Γ)) (fun q => sourceSpareRow (c q.1) p (m q.1) q.2)

theorem sourceSpareKernel_markov (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {m : A → X} (hm : Measurable m) (p : ℝ) :
    IsMarkovKernel (sourceSpareKernel K c m p) :=
  retainingMap_markov _ (sourceSpareRow_measurable hc hm p)

theorem sourceSpareKernel_apply (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {m : A → X} (hm : Measurable m) (p : ℝ) (y : A)
    (hc₁ : c y < 1) :
    sourceSpareKernel K c m p y = physicalMomentumLaw (sourceSparePrior K c m y) (c y) p := by
  rw [sourceSpareKernel,retainingMap_apply _ (sourceSpareRow_measurable hc hm p),Kernel.prod_apply,
    Kernel.const_apply,sourceSparePrior_apply K hc hm]
  exact source_spare_fibre_matches_physical (K y) hc₁ (m y)

theorem sourceSpareJoint_eq (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {m : A → X} (hm : Measurable m) (p : ℝ) :
    ((ν ⊗ₘ K).prod Γ).map (fun z => (z.1.1,sourceSpareRow (c z.1.1) p (m z.1.1) (z.1.2,z.2))) =
      ν ⊗ₘ sourceSpareKernel K c m p :=
  noisy_retainingMap_law ν K Γ (sourceSpareRow_measurable hc hm p)

theorem sourceInterpolateRow_measurable {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h) (p : ℝ) :
    Measurable (fun q : A×(X×X) => interpolatedRow (k q.1) (h q.1) p q.2) := by
  unfold interpolatedRow
  fun_prop

def sourceInterpolateKernel (K : Kernel A X) (k h : A → ℝ) (p : ℝ) : Kernel A X :=
  retainingMap (K.prod (Kernel.const A Γ)) (fun q => interpolatedRow (k q.1) (h q.1) p q.2)

theorem sourceInterpolateKernel_markov (K : Kernel A X) [IsMarkovKernel K]
    {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h) (p : ℝ) :
    IsMarkovKernel (sourceInterpolateKernel K k h p) :=
  retainingMap_markov _ (sourceInterpolateRow_measurable hk hh p)

theorem sourceInterpolateKernel_apply (K : Kernel A X) [IsMarkovKernel K]
    {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h) (p : ℝ) (y : A) :
    sourceInterpolateKernel K k h p y = interpolatedLaw (K y) (k y) (h y) p := by
  rw [sourceInterpolateKernel,retainingMap_apply _ (sourceInterpolateRow_measurable hk hh p),
    Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem sourceInterpolateJoint_eq (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K]
    {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h) (p : ℝ) :
    ((ν ⊗ₘ K).prod Γ).map (fun z => (z.1.1,interpolatedRow (k z.1.1) (h z.1.1) p (z.1.2,z.2))) =
      ν ⊗ₘ sourceInterpolateKernel K k h p :=
  noisy_retainingMap_law ν K Γ (sourceInterpolateRow_measurable hk hh p)

end
end ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitPhysicalSourceKernels
#print axioms sourceSpareKernel_apply
#print axioms sourceSpareJoint_eq
#print axioms sourceInterpolateKernel_apply
#print axioms sourceInterpolateJoint_eq
