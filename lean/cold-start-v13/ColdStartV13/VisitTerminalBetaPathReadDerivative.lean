import ColdStartV13.VisitTerminalBetaRowNormal

namespace ColdStartV13.VisitTerminalBetaPathReadDerivative
open Real
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalBetaRowNormal
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
noncomputable section
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact original beta trajectory derivative on one and the same raw
Gaussian tape. Its Y,N coordinates do not move; only the one noisy
momentum read differentiates along the physical β tangent. -/
theorem actual (e d₀ n : C) {b : ℝ} (hb : b≠0)
    (hV : 0<1-inner ℝ (row e d₀ b) (row e d₀ b)) (x : Tape S C E) :
    HasDerivAt (fun a=>read (S:=S) n (betaPath e d₀ a) x)
      (0,(0,line (betaSpeed e d₀ b) x)) b := by
  let K : (C×ℝ)→L[ℝ]E := x.2.1.comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.snd ℝ C ℝ).smulRight x.2.2
  have h := K.hasFDerivAt.comp_hasDerivAt b (derivative e d₀ hb hV)
  change HasDerivAt (fun a=>line (betaPath e d₀ a) x) (line (betaSpeed e d₀ b) x) b at h
  exact (hasDerivAt_const (x:=b) (c:=x.1)).prodMk ((hasDerivAt_const (x:=b) (c:=line (n,0) x)).prodMk h)

end
end ColdStartV13.VisitTerminalBetaPathReadDerivative
#print axioms ColdStartV13.VisitTerminalBetaPathReadDerivative.actual
