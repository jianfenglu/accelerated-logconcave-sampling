import ColdStartV13.VisitTerminalBorelJets
import ColdStartV13.VisitCoefficientMaterialLaw
import ColdStartV13.ComparisonPhysicalDraws
namespace ColdStartV13.VisitTerminalBorelSource
open MeasureTheory ProbabilityTheory InformationTheory Set Filter InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ParametricRetainedLikelihood
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitTerminalBorelJets ColdStartV13.ComparisonPhysicalDraws
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open scoped Topology ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Op" => X→L[ℝ]X
local notation "N" => Fin (Module.finrank ℝ X)

theorem read_joint (β : T→ℝ) (hb : Measurable β) (e : T→Fin m→ℝ)
    (he : ∀j,Measurable (fun t=>e t j)) :
    Measurable (fun q : T×Y=>normalizedRead (β q.1) (e q.1) q.2) := by
  have hblock (j : Fin m) : Measurable (fun y : Y=>block y j) := by
    exact (readBlock (d:=d) j).continuous.measurable
  simp only [normalizedRead,smul_apply,read_sum]
  exact (hb.comp measurable_fst).inv.smul (Finset.measurable_sum _ (fun j _=>
    ((he j).comp measurable_fst).smul ((hblock j).comp measurable_snd)))

/-- Entire varying retained source, true full density and score plus all
curvature columns, on the same diagonal in history and precision. -/
theorem frame_cost (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hb0 : ∀t,0<β t) (hβ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j)) (hlen : ∀t,(∑j,e t j^2)=(β t)^2)
    [MeasurableSpace Op] [BorelSpace Op] (B : T×Y→Op) (hB : Measurable B) :
    Measurable (fun t=>∫⁻ y,∑k : Option N, ENNReal.ofReal
       (‖B (t,y) (column (K t) (β t) (normalizedRead (β t) (e t) y) k)‖^2)
       ∂(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst) := by
  let R := fun q : T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR : Measurable R := read_joint β hb e he
  let F := fun q : T×Y=>∑ k : Option N, ENNReal.ofReal
    (‖B q (column (K q.1) (β q.1) (R q) k)‖^2)
  have hF : Measurable F := by
    refine Finset.measurable_sum _ (fun k _=>?_ )
    have hC := (column_joint K β hb hβ k).comp (measurable_fst.prodMk hR)
    have hEval : Continuous (fun z : Op×X=>z.1 z.2) := continuous_fst.clm_apply continuous_snd
    exact (((hEval.measurable.comp (hB.prodMk hC)).norm.pow_const 2).ennreal_ofReal)
  let D := fun q : T×Y => ENNReal.ofReal (Real.exp (ell (K q.1) (β q.1) (R q)))
  have hD : Measurable D :=
    (((parametric_ell_measurable K hb).comp (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  have h := (hD.mul hF).lintegral_prod_right' (ν:=stdGaussian Y)
  convert h using 1
  funext t
  rw [law_density (K t) (hb0 t) (hβ t) (e t) (hlen t)]
  have hmD : Measurable (fun y : Y=>D (t,y)) := hD.comp (measurable_const.prodMk measurable_id)
  have hmF : Measurable (fun y : Y=>F (t,y)) := hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul₀ hmD.aemeasurable hmF.aemeasurable
end
end ColdStartV13.VisitTerminalBorelSource
#print axioms ColdStartV13.VisitTerminalBorelSource.frame_cost
