import ColdStartV13.VisitTerminalMaterialSum
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! Measurability of the actual material energy in the coefficient parameter,
proved via a compact interval clamp, the joint material identity, and the
Gaussian density of the actual full row. -/
namespace ColdStartV13.VisitTerminalParamMeas
open MeasureTheory ProbabilityTheory Filter Set Finset InformationTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientResidualMotion ColdStartV13.VisitCoefficientCompactMotion
open ColdStartV13.RetainedWarmLikelihood
open scoped Topology ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X
local notation "Γ" => stdGaussian Y

/-- Integrated material cost for a joint continuous residual, velocity and
Gaussian weight on a compactly reparametrized time path. -/
theorem integral_meas (F D : ℝ→Y→ℝ) (W : ℝ×Y→Y) (Ψ : ℝ×Y→ℝ)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hW : Continuous W) (hΨ : Continuous Ψ) :
    Measurable (fun s=>∫ y,Ψ (s,y)*(D s y+fderiv ℝ (F s) y (W (s,y)))^2 ∂Γ) := by
  let : MeasurableSpace (Y→L[ℝ]ℝ) := borel _
  let : BorelSpace (Y→L[ℝ]ℝ) := ⟨rfl⟩
  have hdf : Measurable (fun q : ℝ×Y=>fderiv ℝ (F q.1) q.2) := measurable_fderiv_with_param ℝ (f:=F) hF
  have heval : Continuous (fun q : (Y→L[ℝ]ℝ)×Y=>q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hM : Measurable (fun q : ℝ×Y=>D q.1 q.2+fderiv ℝ (F q.1) q.2 (W q)) :=
    hD.measurable.add (heval.measurable.comp (hdf.prodMk hW.measurable))
  exact (hΨ.measurable.mul (hM.pow_const 2)).stronglyMeasurable.integral_prod_right'.measurable
end
end ColdStartV13.VisitTerminalParamMeas
#print axioms ColdStartV13.VisitTerminalParamMeas.integral_meas
