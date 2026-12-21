import ColdStartV13.VisitTerminalParamMeas
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! Measurability of the actual material energy in the coefficient parameter,
proved via a compact interval clamp, the joint material identity, and the
Gaussian density of the actual full row. -/
namespace ColdStartV13.VisitTerminalClamped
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

set_option maxHeartbeats 350000 in
theorem measurable_cost (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hβ : β^2<1) (hab : a≤b)
    (e h : ℝ→Fin m→ℝ) {J : Set ℝ} (hJ : ∀t∈Icc a b,J∈𝓝 t)
    (he : ∀s∈J,∀k, HasDerivAt (fun r=>e r k) (h s k) s)
    (hh : ∀k,ContinuousOn (fun s=>h s k) J)
    (B : Y→ℝ) (hB : ContDiff ℝ 1 B) (N : Y→Y) (hN : ContDiff ℝ 2 N) :
    let t := fun s : ℝ=>max a (min s b)
    let F := fun s=>residual μ β (e (t s)) B N
    let D := fun s=>motion μ β (e (t s)) (h (t s)) N
    let W := fun q : ℝ×Y=>velocity μ β (e (t q.1)) (h (t q.1)) q.2
    let Ψ := fun q : ℝ×Y=>Real.exp (ell μ β (normalizedRead β (e (t q.1)) q.2))
    Measurable (fun s=>∫ y,Ψ (s,y)*(D s y+fderiv ℝ (F s) y (W (s,y)))^2 ∂Γ) := by
  intro t F D W Ψ
  have ht : Continuous t := continuous_const.max (continuous_id.min continuous_const)
  have hc (s : ℝ) : t s ∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hj (s : ℝ) : t s∈J := mem_of_mem_nhds (hJ _ (hc s))
  have H (k) : ContinuousOn (fun s=>e s k) J := fun s hs=>(he s hs k).continuousAt.continuousWithinAt
  have Hpair : Continuous (fun q : ℝ×Y=>(t q.1,q.2)) := (ht.comp continuous_fst).prodMk continuous_snd
  have hmem (q : ℝ×Y) : (t q.1,q.2)∈J ×ˢ univ := ⟨hj _,mem_univ _⟩
  have hf := ColdStartV13.VisitCoefficientResidualMotion.joint μ hβ e h H hh B hB N hN
  have hF : Continuous (Function.uncurry F) := hf.1.comp_continuous (f:=fun q : ℝ×Y=>(t q.1,q.2)) Hpair hmem
  have hD : Continuous (Function.uncurry D) := hf.2.comp_continuous (f:=fun q : ℝ×Y=>(t q.1,q.2)) Hpair hmem
  have hW : Continuous W := (w_cont μ hβ H hh).comp_continuous (f:=fun q : ℝ×Y=>(t q.1,q.2)) Hpair hmem
  have hΨ : Continuous Ψ := (wt_cont μ hβ H).comp_continuous (f:=fun q : ℝ×Y=>(t q.1,q.2)) Hpair hmem
  exact ColdStartV13.VisitTerminalParamMeas.integral_meas F D W Ψ hF hD hW hΨ
end
end ColdStartV13.VisitTerminalClamped
#print axioms ColdStartV13.VisitTerminalClamped.measurable_cost
