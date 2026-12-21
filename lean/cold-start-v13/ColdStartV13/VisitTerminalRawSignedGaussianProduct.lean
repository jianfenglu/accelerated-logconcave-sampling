import ColdStartV13.VisitTerminalObservedRetainedSigned
namespace ColdStartV13.VisitTerminalRawSignedGaussianProduct
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitTerminalObservedSignedPayload
open ColdStartV13.VisitStackPolynomialLogTransport ColdStartV13.VisitStackPrechartLogProduct
open ColdStartV13.VisitStackExponentialDensityJet ColdStartV13.VisitComplementDensity
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 750000
variable {X G E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 [NormedAddCommGroup G][InnerProductSpace ℝ G][FiniteDimensional ℝ G][MeasurableSpace G][BorelSpace G]
 [NormedAddCommGroup E][NormedSpace ℝ E]

omit [MeasurableSpace G] [BorelSpace G] in
/-- Add exactly the independent observation Gaussian to the original
signed bank. Both the old mark numerator and the full density keep
their true ratio to this same product law. -/
theorem actual (p:X→ℝ)(hp:ContDiff ℝ ω p)(hp0:∀x,0<p x)(hP:Relative p p)
    (f:X→E)(hf:ContDiff ℝ ∞ f)(hF:Relative f p):
    let q:=pairDensity (E:=G) p
    let g:=fun z:X×G=>stdDensity z.2 • f z.1
    ContDiff ℝ ω q ∧ ContDiff ℝ ∞ g ∧ Relative q q ∧ Relative g q:=by
  intro q g
  let A:=ContinuousLinearMap.fst ℝ X G
  let B:=ContinuousLinearMap.snd ℝ X G
  let r:=stdDensity ∘ B
  have hc:ContDiff ℝ ω r:=by
    rw [show r=(fun z=>exp (gaussLog (B z))) by funext z;exact stdDensity_exp_log _]
    exact (gaussLogAnalytic.comp B.contDiff).exp
  have hr₀(z:X×G):0<r z:=stdDensity_pos _
  have hR:Relative r r:=by
    intro n
    obtain ⟨A,hA,hA'⟩:=poly_comp gaussLog B gaussLogAnalytic B.contDiff (gaussLog_jet n)
      (VisitStackBoundedJetLinear.linear B n) B.lipschitzWith
    refine ⟨(n.factorial:ℝ)*A^n,by positivity,1*n,?_⟩
    intro x
    have h:=exp_ratio (gaussLog ∘ B) (gaussLogAnalytic.comp B.contDiff) hA hA' x
    change ‖iteratedFDeriv ℝ n (fun y=>stdDensity (B y)) x‖≤_ * stdDensity (B x)
    simpa only [Function.comp_apply,←stdDensity_exp_log] using h
  have hQ:ContDiff ℝ ω q:=(hp.comp A.contDiff).mul hc
  have hfA:ContDiff ℝ ∞ (f ∘ A):=hf.comp A.contDiff
  have hpA:ContDiff ℝ ∞ (p ∘ A):=(hp.comp A.contDiff).of_le (by simp)
  have rA:Relative (f ∘ A) (p ∘ A):=pull hf hF (fun x=>(hp0 x).le) A
  have pA:Relative (p ∘ A) (p ∘ A):=pull (hp.of_le (by simp)) hP (fun x=>(hp0 x).le) A
  have hcAll:ContDiff ℝ ∞ r:=hc.of_le (by simp)
  refine ⟨hQ,hcAll.smul hfA,?_ ,?_⟩
  · have h:=ColdStartV13.VisitTerminalSignedNativeNumerator.smul hpA hcAll
      (fun z=>(hp0 (A z)).le) (fun z=>(hr₀ z).le) pA hR
    have eq:(fun z:X×G=>r z • (p ∘ A) z)=q:=by
      funext z;change stdDensity z.2*p z.1=p z.1*stdDensity z.2;ring
    rw [eq] at h
    exact h
  · exact ColdStartV13.VisitTerminalSignedNativeNumerator.smul hfA hcAll
      (fun z=>(hp0 (A z)).le) (fun z=>(hr₀ z).le) rA hR
end
end ColdStartV13.VisitTerminalRawSignedGaussianProduct
#print axioms ColdStartV13.VisitTerminalRawSignedGaussianProduct.actual
