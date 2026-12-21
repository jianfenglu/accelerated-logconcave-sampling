import ColdStartV13.VisitSharpPhysicalHistory
import ColdStartV13.VisitCanonicalSharpPair
import ColdStartV13.VisitAdjointHilbertPair
import ColdStartV13.StandardAxiomAudit

/-! In particular at the first successor, control the original signed pairing by the
actual output regularizer and phase entropy. No Gaussian substitution at the output. -/
namespace ColdStartV13.V0903SeedSuccessorLower
open MeasureTheory ProbabilityTheory InformationTheory Real InnerProductSpace Set Filter
open ComparisonTableTree (Frame)
open VisitArrayConditioning (Space)
open VisitSharpObservationKernel (bracketLaw)
open RandomLengthDisintegration KineticActualHistoryAveraging KineticCanonicalFisherHistory
open GibbsCurvature (gibbs)
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

theorem actual {d p j:ℕ}{q L:ℝ}(F:Frame p q L (Space d))(n:ℕ){ξ:ℝ}(hξ:0≤ξ)
    {L₀:ℝ}(hL:1≤L₀){V:Space d→ℝ}(hV:ContDiff ℝ 1 V)[IsProbabilityMeasure (gibbs V)]
    {c:NNReal}(hLip:LipschitzWith c (gradient V)) (k:Fin (j+1)→ℝ)
    (hs:∀i,k i∈Ico (1/32:ℝ) (1/16))
    (hFin:sourcePhaseEntropy F n ξ (j+1) (gibbs V) k≠⊤) :
    let P:=VisitCanonicalSharpPair.pair (bracketLaw F n ξ L₀) (VisitSharpPosition.mark F n ξ V)
      (VisitSharpMomentum.mark F n ξ) (j+1) k
    let R:=sourceRegularizer F n ξ V (1/32) (j+1) k
    let H:=(sourcePhaseEntropy F n ξ (j+1) (gibbs V) k).toReal
    |P|≤65536*R+33/2*H := by
  intro P R H
  let Z:=fun w=>VisitSharpMomentum.mark F n ξ (j+1) (k,w)
  let U:=fun w=>VisitSharpPosition.mark F n ξ V (j+1) (k,w)
  let μ:=bracketLaw F n ξ L₀ (j+1) k
  let I:=canonicalFisher F n ξ V (j+1) k
  let K:=sourceMomentumEntropy F n ξ (j+1) (gibbs V) k
  let Q:=pastKernel F n ξ (j+1) k
  let u:=∫w,‖U w‖^2 ∂μ
  let z:=∫w,‖Z w‖^2 ∂μ
  obtain ⟨hu,iu⟩:=VisitSharpPhysicalHistory.position_energy F n ξ L₀ hL hV hLip (j+1) k hs
  obtain ⟨hz,iz⟩:=VisitSharpMomentum.bracket_energy F n ξ L₀ hL (j+1) k (gibbs V) hFin
  change u≤I at iu
  change z≤33*K at iz
  have hk0:0≤K:=by
    change 0≤(klDiv Q ((gibbs V).prod (stdGaussian (Space d)))).toReal-(klDiv Q.fst (gibbs V)).toReal
    rw [←(KineticPhaseEntropyBudget.phase_conditional_entropy_eq Q (gibbs V) (stdGaussian (Space d)) hFin).2.2]
    exact ENNReal.toReal_nonneg
  have hk : K≤H:=by
    change H-(klDiv Q.fst (gibbs V)).toReal≤H
    exact sub_le_self _ ENNReal.toReal_nonneg
  have pay : I≤131072*R:=by
    change I≤131072*((1/32:ℝ)^2/128*I+ξ*K)
    linarith only [mul_nonneg hξ hk0]
  have hu₀ : 0≤u:=integral_nonneg (fun _=>sq_nonneg _)
  have hz₀ : 0≤z:=integral_nonneg (fun _=>sq_nonneg _)
  have h := (VisitAdjointHilbertPair.inner_pair_energy μ U Z hu hz).2
  change |P|≤sqrt u*sqrt z at h
  exact h.trans (by nlinarith only [sq_nonneg (sqrt u-sqrt z),sq_sqrt hu₀,sq_sqrt hz₀,iu,iz,hk,pay])

end
end ColdStartV13.V0903SeedSuccessorLower
#assert_standard_axioms ColdStartV13.V0903SeedSuccessorLower.actual
#print axioms ColdStartV13.V0903SeedSuccessorLower.actual
