import ColdStartV13.VisitCoefficientBracketLaw
/-! The split conditional spare measure is exactly the V08.03 selected
Bayes kernel and native physical momentum law at the same precision. -/
namespace ColdStartV13.VisitCoefficientNativeSpareLaw
open MeasureTheory ProbabilityTheory Real Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitFullArraySpareDerivative ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientBracketLaw ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem kernel_at (μ : Measure X) [IsProbabilityMeasure μ] (J : X→L[ℝ]Y) {b : ℝ}
    (hb : b^2<1) (A : Y) : standardizedBayes μ J b A=
      fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A) := by
  let : IsMarkovKernel (posteriorReadKernel μ J b) := posteriorReadKernel_markov μ J hb
  unfold standardizedBayes
  rw [sourceSparePrior_apply _ measurable_const (J.adjoint.measurable.fun_const_smul b),posteriorReadKernel_apply]

theorem physical_test (μ : Measure X) [IsProbabilityMeasure μ] (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1)
    {b p β : ℝ} (hb : b^2≤1/128) (hp : 10≤p) (hβ₀ : 0<β) (hβ : β^2=p/(1+p))
    (G : Y×X→ℝ≥0∞) (hm : Measurable G) :
    let J := lift (d:=d) v
    let e := coeff v b (√(spareVariance (b^2) p))
    let K := standardizedBayes μ J b
    (∫⁻ y,G (keep y,spare y) ∂(sourceRetainedJoint μ (axis β e) β).fst)=
      ∫⁻ A,(∫⁻ S,G (A,S) ∂physicalMomentumLaw (K A) (b^2) p) ∂(sourceRetainedJoint μ J b).fst := by
  intro J e K
  let r := √(spareVariance (b^2) p)
  have hb1 : b^2<1 := by linarith
  have hβ1 : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hvar := spare_variance_bounds (sq_nonneg b) hb hp
  have hbr : β^2=b^2+r^2 := by dsimp only [r];rw [sq_sqrt (by linarith [hvar.1]),hβ,spareVariance];ring
  have HK : IsMarkovKernel K := standardizedBayes_markov μ J hb1
  apply (test μ v hv hb1 hβ₀ hβ1 hbr G hm).trans
  apply lintegral_congr
  intro A
  change (∫⁻ S,G (A,S) ∂retainedLaw (fixedRetainedPrior (retainedPrior μ b (J.adjoint A)) (b^2) (b • J.adjoint A)) (absoluteGain (b^2) p))=_
  rw [←kernel_at μ J hb1 A]
  change (∫⁻ S,G (A,S) ∂retainedLaw (K A) (absoluteGain (b^2) p))=_
  rw [reference_noise]
end
end ColdStartV13.VisitCoefficientNativeSpareLaw
#print axioms ColdStartV13.VisitCoefficientNativeSpareLaw.physical_test
