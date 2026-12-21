import ColdStartV13.VisitTerminalBorelSource
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Signed Bochner expectation of a genuine native full-tape observable.
Unlike a fresh-coordinate split, this renders the original varying law
by its exact density over the common fixed full Gaussian space. -/
namespace ColdStartV13.VisitImpulseSignedObservableBorel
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
    (F:T×Y→ℝ) (hF:Measurable F):
    Measurable (fun t=>∫ y,F (t,y) ∂(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst) := by
  let R:=fun q:T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR:Measurable R:=read_joint β hb e he
  let D:=fun q:T×Y=>Real.exp (ell (K q.1) (β q.1) (R q))
  have hD:Measurable D:=((parametric_ell_measurable K hb).comp
    (measurable_fst.prodMk hR)).exp
  have h:Measurable (fun t=>∫ y,D (t,y)*F (t,y) ∂stdGaussian Y):=
    (hD.mul hF).stronglyMeasurable.integral_prod_right'.measurable
  convert h using 1
  funext t
  rw [law_density (K t) (hb₀ t) (hb₁ t) (e t) (hlen t)]
  have hmD:Measurable (fun y:Y=>ENNReal.ofReal (D (t,y))):=
    (hD.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmD (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) _]
  apply integral_congr_ae
  filter_upwards with y
  change (ENNReal.ofReal (D (t,y))).toReal • F (t,y)=_
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]

end
end ColdStartV13.VisitImpulseSignedObservableBorel
#print axioms ColdStartV13.VisitImpulseSignedObservableBorel.integral
