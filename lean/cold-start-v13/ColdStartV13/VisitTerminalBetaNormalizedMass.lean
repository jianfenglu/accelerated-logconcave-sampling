import ColdStartV13.VisitTerminalBetaGaussianDensityJet
import ColdStartV13.VisitTerminalBetaGaussianMass

namespace ColdStartV13.VisitTerminalBetaNormalizedMass
open Real MeasureTheory
open ColdStartV13.VisitTerminalBetaGaussianJet
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open scoped Topology
noncomputable section

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Differentiate the actual normalized Gaussian marginal on each old
slice. The fixed physical raw measure is never replaced by a
conditioned version with an artificial moment bound; the variance
normalization contributes its exact first term. -/
theorem actual (μ : Measure A) (Z : A→E×E) (hZ : Measurable Z)
    (F : A→ℝ) (hF : Measurable F) (hI : Integrable (fun x=>(1+‖Z x‖)*|F x|) μ)
    (k C χ : ℝ) {b : ℝ} (hb : b≠0) (hv : 0<var χ b) (o : E) :
    HasDerivAt (fun t=>∫ x,density k C χ t (Z x) o*F x ∂μ)
      (∫ x,density k C χ b (Z x) o*
        (rate χ b (Z x) o+k*varDeriv χ b/(var χ b))*F x ∂μ) b := by
  let N := fun t=>C*(var χ t)^k
  let V := k*varDeriv χ b/(var χ b)
  let W := fun t x=>weight χ t (Z x) o*F x
  let W' := fun x=>weight χ b (Z x) o*rate χ b (Z x) o*F x
  have hN : HasDerivAt N (N b*V) b := by
    have h := ((variance_derivative χ hb).rpow_const (Or.inl hv.ne') (p:=k)).const_mul C
    convert h using 1
    dsimp [N,V]
    rw [rpow_sub hv,rpow_one]
    ring
  obtain ⟨hm,hδ,hR⟩ := VisitTerminalBetaGaussianMass.data μ Z hZ F hF hI χ hb hv o
  change Integrable (W b) μ at hm
  change Integrable W' μ at hδ
  change HasDerivAt (fun t=>∫x,W t x ∂μ) (∫x,W' x ∂μ) b at hR
  have hRate :
      (∫ x,density k C χ b (Z x) o*
        (rate χ b (Z x) o+k*varDeriv χ b/(var χ b))*F x ∂μ) =
      N b*V*(∫x,W b x ∂μ)+N b*(∫x,W' x ∂μ) := by
    calc
      _ = ∫ x,(N b*V)*W b x+N b*W' x ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x=>by dsimp only [density,N,V,W,W']; ring)
      _ = _ := by
        rw [integral_add (hm.const_mul (N b*V)) (hδ.const_mul (N b)),integral_const_mul,integral_const_mul]
  rw [hRate]
  apply (hN.mul hR).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t=>by
    change (∫ x,density k C χ t (Z x) o*F x ∂μ)=N t*(∫ x,W t x ∂μ)
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by dsimp only [density,N,W]; ring))

end
end ColdStartV13.VisitTerminalBetaNormalizedMass
#print axioms ColdStartV13.VisitTerminalBetaNormalizedMass.actual
