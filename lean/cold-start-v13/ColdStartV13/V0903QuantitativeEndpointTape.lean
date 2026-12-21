import ColdStartV13.V0903QuantitativeEndpointDensity

/-! Pull the normalized physical endpoint pairing back to the same original
two-innovation tape as the clock derivative. In particular both marks are
tested at the same retained observation; no independent draws or arbitrary
representatives of the conditional scores enter. -/
namespace ColdStartV13.V0903QuantitativeEndpointTape
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open VisitArrayConditioning (Space)
open V0903TimeScoreCoordinates (mark Domain)
open RelativeDeBruijn (densityLaw logRatio)
open VisitSparePhysical (precisionGain)
open ComparisonMomentStep (noisyPhase noisyPhase_probability)
open VisitComplementDensity (pairDensity)
open V0106RefreshScores (physical observed)
open scoped MeasureTheory
noncomputable section
variable {d:ℕ}{A:Type*}[MeasurableSpace A]
local notation "X" => Space d
local notation "S" => X×X

theorem actual (μ:Measure A)(T:A→S)(mT:Measurable T)
    (Q:Measure S)[IsProbabilityMeasure Q]{b:ℝ}(hb:0<b){p:ℝ}(hp:10≤p)
    (prior:Measure X)[IsProbabilityMeasure prior](F:S→ℝ)
    (dv:Differentiable ℝ (GaussianConvolution.smoothedPotential prior 1)):
    let β:=precisionGain p
    let r:=HeatEquation.density prior 1
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let g:=pairDensity (E:=X) r
    let L:=logRatio F g
    let u:=mark L (inl ℝ X X)
    let w:=mark L (inr ℝ X X)
    let Λ:=noisyPhase Q b 0
    let _ := noisyPhase_probability Q b 0
    μ.map T=observed Λ β → μ.map T=densityLaw ν F → Domain («X»:=X) ν F g →
    (∫z,inner ℝ (u (T z)) (w (T z)) ∂μ)/β=physical Q b 0 p (GaussianConvolution.smoothedPotential prior 1):=by
  intro β r ν g L u w Λ _ mp lf dom
  obtain ⟨pf,cf,cL,_,_⟩:=dom
  have bill:=V0903QuantitativeEndpointDensity.actual Q hb hp F (cf.differentiable (by norm_num)) pf _
    dv r (V0903QuantitativeEndpointDensity.heat prior) (mp.symm.trans lf)
  have cU:Continuous u:=V0903TimeScoreCoordinates.continuous_mark _ cL _
  have cW:Continuous w:=V0903TimeScoreCoordinates.continuous_mark _ cL _
  have mH:AEStronglyMeasurable (fun z=>inner ℝ (u z) (w z)) (μ.map T):=(cU.inner cW).aestronglyMeasurable
  have t:=integral_map mT.aemeasurable mH
  rw [mp] at t
  rw [←t,div_eq_inv_mul]
  exact bill.2.2.symm
end
end ColdStartV13.V0903QuantitativeEndpointTape
#assert_standard_axioms ColdStartV13.V0903QuantitativeEndpointTape.actual
