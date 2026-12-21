import ColdStartV13.V0903SeedSuccessorLower

namespace ColdStartV13.V0903SeedSuccessorIntegral
open MeasureTheory ProbabilityTheory InformationTheory Real InnerProductSpace Set Filter
open ComparisonTableTree (Frame)
open VisitArrayConditioning (Space)
open VisitSharpObservationKernel (bracketLaw)
open RandomLengthDisintegration KineticActualHistoryAveraging KineticCanonicalFisherHistory
open GibbsCurvature (gibbs)
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

/-- Integrability and lower bound for the original canonical output, on the
very same scalar length law as the two heat inputs. -/
theorem averaged {d p j:ℕ}{q L:ℝ}(F:Frame p q L (Space d))(n:ℕ){ξ:ℝ}(hξ:0≤ξ)
    {L₀:ℝ}(hL:1≤L₀){V:Space d→ℝ}(hV:ContDiff ℝ 1 V)[IsProbabilityMeasure (gibbs V)]
    {c:NNReal}(hLip:LipschitzWith c (gradient V)) (k:ℝ→Fin (j+1)→ℝ)(hm:Measurable k)
    (ℓ:Measure ℝ)(hs:∀ᵐ s ∂ℓ,∀i,k s i∈Ico (1/32:ℝ) (1/16))
    (hFin:∀ᵐ s ∂ℓ,sourcePhaseEntropy F n ξ (j+1) (gibbs V) (k s)≠⊤) :
    let N:=fun s=>VisitCanonicalSharpPair.pair (bracketLaw F n ξ L₀) (VisitSharpPosition.mark F n ξ V)
      (VisitSharpMomentum.mark F n ξ) (j+1) (k s)
    let R:=fun s=>sourceRegularizer F n ξ V (1/32) (j+1) (k s)
    let H:=fun s=>(sourcePhaseEntropy F n ξ (j+1) (gibbs V) (k s)).toReal
    Integrable R ℓ → Integrable H ℓ → Integrable N ℓ ∧
      -(65536*(∫s,R s ∂ℓ)+33/2*(∫s,H s ∂ℓ))≤(∫s,N s ∂ℓ) := by
  intro N R H iR iH
  let : ∀t:ℕ,IsMarkovKernel (bracketLaw F n ξ L₀ t) := VisitSharpObservationKernel.bracketLaw_markov F n ξ L₀ hL
  have mN: Measurable N :=
    (VisitCanonicalSharpPair.pair_measurable (bracketLaw F n ξ L₀)
      (VisitSharpPosition.mark F n ξ V) (VisitSharpMomentum.mark F n ξ)
      (VisitSharpPosition.mark_measurable F n ξ hV) (VisitSharpMomentum.mark_measurable F n ξ) (j+1)).comp hm
  have bd:∀ᵐ s ∂ℓ,|N s|≤65536*R s+33/2*H s:=by
    filter_upwards [hs,hFin] with s hk hf
    exact V0903SeedSuccessorLower.actual F n hξ hL hV hLip (k s) hk hf
  have iP:Integrable (fun s=>65536*R s+33/2*H s) ℓ :=
    (iR.const_mul _).add (iH.const_mul _)
  have iN:Integrable N ℓ := iP.mono' mN.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using bd)
  refine ⟨iN,?_⟩
  have bound:=integral_mono_ae iN.neg iP (bd.mono (fun s hr=>(neg_le_abs (N s)).trans hr))
  change (∫s,-N s ∂ℓ)≤∫s,65536*R s+33/2*H s ∂ℓ at bound
  rw [integral_neg,integral_add (iR.const_mul _) (iH.const_mul _),integral_const_mul,integral_const_mul] at bound
  linarith only [bound]

end
end ColdStartV13.V0903SeedSuccessorIntegral
#assert_standard_axioms ColdStartV13.V0903SeedSuccessorIntegral.averaged
#print axioms ColdStartV13.V0903SeedSuccessorIntegral.averaged
