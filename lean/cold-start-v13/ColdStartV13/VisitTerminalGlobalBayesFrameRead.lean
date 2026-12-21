import ColdStartV13.VisitTerminalGlobalBayesSplit
namespace ColdStartV13.VisitTerminalGlobalBayesFrameRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalObservedImpulseEnvelope (shear)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ProbabilityTheory MeasureTheory ContDiff
noncomputable section
set_option maxHeartbeats 820000
variable {X K V:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][CompleteSpace V]
local notation "S" => X×X
local notation "M" => (Measure.prod (Measure.prod (volume:Measure X) (volume:Measure X)) (volume:Measure K))
local notation "H" => (Measure.prod (Measure.prod (volume:Measure X) (volume:Measure X)) (volume:Measure X))

/-- Test a true original raw source mark through its actual old-side/noisy-row
conditional law. The result is precisely the canonical N-first frame
representative, not an arbitrary a.e. version of the corresponding mark. -/
theorem actual (μ:Measure (S×K))[IsProbabilityMeasure μ](g:S×K→ℝ)
    (hμ:μ=densityLaw M g)(hg:ContDiff ℝ ω g)(hg0:∀z,0<g z)(hT:TameRatio g 1)
    (e:ℕ→ℕ)(hR:∀n,∃C≥0,∀z,‖iteratedFDeriv ℝ n g z‖≤C*(1+‖z‖)^(e n)*g z)
    (F:S×K→V)(hF:ContDiff ℝ ∞ F)(iF:Integrable F μ)
    (C₀:S×K→L[ℝ]X)(C:X×K→L[ℝ]X)(hC:∀y n k,C₀ ((y,n),k)=C (y,k))
    {σ:ℝ}(hσ:0<σ)(m:X→ℝ)(hm:∀n,0<m n):
    let ρ:=μ.prod (stdGaussian X)
    let G:=fun z:(S×K)×X=>(z.1.1,C₀ z.1+σ • z.2)
    let Q:=fun z:(S×K)×X=>((G z).1.2,((G z).1.1,(G z).2))
    let T:=(shear C σ hσ.ne').symm
    let gₙ:=fun n (z:X×K)=>g ((z.1,n),z.2)/m n
    let Fₙ:=fun n (z:X×K)=>F ((z.1,n),z.2)
    let φ:=fun n (z:S)=>(∫k:K,pairDensity (gₙ n) (T (z,k)))⁻¹ •
      (∫k:K,pairDensity (gₙ n) (T (z,k)) • Fₙ n (T (z,k)).1)
    ρ[(fun z=>F z.1)|MeasurableSpace.comap G inferInstance]=ᵐ[ρ]
      (fun z=>φ (Q z).1 (Q z).2) :=by
  intro ρ G Q T gₙ Fₙ φ
  let m₀:Measure (S×K):=M
  let m₁:Measure (S×X):=H
  let _:m₀.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure ((volume:Measure X).prod volume) _
  let _:m₁.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure ((volume:Measure X).prod volume) _
  have h:=VisitTerminalObservedExplicitMark.conditional μ m₀ m₁ g hμ hg hg0 hT e hR F hF iF C₀ hσ
  refine h.trans (ae_of_all _ (fun z=>?_))
  have E:=VisitTerminalGlobalBayesSplit.actual g F C₀ C hC hσ (hm (G z).1.2) (G z).1.1 (G z).1.2 (G z).2
  exact E.2.2.symm
end
end ColdStartV13.VisitTerminalGlobalBayesFrameRead
#print axioms ColdStartV13.VisitTerminalGlobalBayesFrameRead.actual
