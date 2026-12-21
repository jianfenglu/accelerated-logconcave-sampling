import ColdStartV13.VisitTerminalBorelSource
import ColdStartV13.VisitMeanForceSourceWeak

/-! Integration of an explicit positive test against the moving
physical full-array law, jointly in arbitrary measurable history. -/
namespace ColdStartV13.VisitMeanForceRawCostBorel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.ParametricRetainedLikelihood ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open scoped ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem actual (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hb0 : ∀t,0<β t) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j)) (hlen : ∀t,(∑j,e t j^2)=(β t)^2)
    (F : T×Y→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun t => ∫⁻ y,F (t,y) ∂rawLaw (K t) (β t) (e t)) := by
  let R := fun q : T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR : Measurable R := VisitTerminalBorelSource.read_joint β hb e he
  let D := fun q : T×Y => ENNReal.ofReal (Real.exp (ell (K q.1) (β q.1) (R q)))
  have hD : Measurable D :=
    (((parametric_ell_measurable K hb).comp (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  have h := (hD.mul hF).lintegral_prod_right' (ν:=stdGaussian Y)
  convert h using 1
  funext t
  rw [rawLaw,law_density (K t) (hb0 t) (hβ t) (e t) (hlen t)]
  have hmD : Measurable (fun y : Y=>D (t,y)) := hD.comp (measurable_const.prodMk measurable_id)
  have hmF : Measurable (fun y : Y=>F (t,y)) := hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul₀ hmD.aemeasurable hmF.aemeasurable

end
end ColdStartV13.VisitMeanForceRawCostBorel
#print axioms ColdStartV13.VisitMeanForceRawCostBorel.actual
