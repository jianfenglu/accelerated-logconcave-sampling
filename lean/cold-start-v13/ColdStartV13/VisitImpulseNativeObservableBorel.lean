import ColdStartV13.VisitTerminalBorelSource

/-! Tonelli applies to the literal full-array laws for arbitrary
nonnegative jointly measurable native tested observables, with the
true varying history kernel and precision. -/
namespace ColdStartV13.VisitImpulseNativeObservableBorel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.ParametricRetainedLikelihood
open scoped ENNReal
noncomputable section
variable {T:Type*} [MeasurableSpace T] {d m:ℕ}
local notation "E"=>Space d
local notation "Y"=>ArraySpace m d

theorem integral (K:Kernel T E) [IsMarkovKernel K] (β:T→ℝ)
    (hb:Measurable β) (hb₀:∀t,0<β t) (hb₁:∀t,(β t)^2<1)
    (e:T→Fin m→ℝ) (he:∀j,Measurable (fun t=>e t j)) (hlen:∀t,(∑j,e t j^2)=(β t)^2)
    (F:T×Y→ℝ≥0∞) (hF:Measurable F):
    Measurable (fun t=>∫⁻ y,F (t,y) ∂(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst) := by
  let R:=fun q:T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR:Measurable R:=read_joint β hb e he
  let D:=fun q:T×Y=>ENNReal.ofReal (Real.exp (ell (K q.1) (β q.1) (R q)))
  have hD:Measurable D:=(((parametric_ell_measurable K hb).comp
    (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  have h:Measurable (fun t=>∫⁻ y,(D (t,y))*(F (t,y)) ∂stdGaussian Y):=
    (hD.mul hF).lintegral_prod_right'
  convert h using 1
  funext t
  rw [law_density (K t) (hb₀ t) (hb₁ t) (e t) (hlen t)]
  have hmD:Measurable (fun y:Y=>D (t,y)):=hD.comp (measurable_const.prodMk measurable_id)
  have hmF:Measurable (fun y:Y=>F (t,y)):=hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul₀ hmD.aemeasurable hmF.aemeasurable

end
end ColdStartV13.VisitImpulseNativeObservableBorel
#print axioms ColdStartV13.VisitImpulseNativeObservableBorel.integral
