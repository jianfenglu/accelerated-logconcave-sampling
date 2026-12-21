import ColdStartV13.VisitTerminalClamped
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! Measurability of the actual material energy in the coefficient parameter,
proved via a compact interval clamp, the joint material identity, and the
Gaussian density of the actual full row. -/
namespace ColdStartV13.VisitTerminalMaterialMeas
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

set_option maxHeartbeats 400000 in
theorem native_cost (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hab : a≤b)
    (e h : ℝ→Fin m→ℝ) {J : Set ℝ} (hJ : ∀t∈Icc a b,J∈𝓝 t)
    (he : ∀s∈J,∀k, HasDerivAt (fun r=>e r k) (h s k) s)
    (hh : ∀k,ContinuousOn (fun s=>h s k) J) (hlen : ∀s∈J,(∑k,e s k^2)=β^2)
    (B : Y→ℝ) (hB : ContDiff ℝ 1 B) (N : Y→Y) (hN : ContDiff ℝ 2 N) :
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let w := fun s=>velocity μ β (e s) (h s)
    let U := fun s y=>fderiv ℝ B y (w s y) - rowAdjoint (arrayV μ β (e s))
      (correctedRow μ β (e s) (h s) N) y
    AEStronglyMeasurable (fun s=>∫ y,(U s y)^2 ∂law s) (volume.restrict (Ioc a b)) := by
  intro law w U
  let t := fun s : ℝ=>max a (min s b)
  have hc (s : ℝ) : t s ∈Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  have hj (s : ℝ) : t s∈J := mem_of_mem_nhds (hJ _ (hc s))
  let F := fun s=>residual μ β (e (t s)) B N
  let D := fun s=>motion μ β (e (t s)) (h (t s)) N
  let W := fun q : ℝ×Y=>w (t q.1) q.2
  let Ψ := fun q : ℝ×Y=>Real.exp (ell μ β (normalizedRead β (e (t q.1)) q.2))
  let M := fun q : ℝ×Y=>D q.1 q.2+(fderiv ℝ (F q.1) q.2) (W q)
  have hA := ColdStartV13.VisitTerminalClamped.measurable_cost μ hβ hab e h hJ he hh B hB N hN
  change Measurable (fun s=>∫ y,Ψ (s,y)*(M (s,y))^2 ∂Γ) at hA
  refine (hA.aestronglyMeasurable (μ:=volume.restrict (Ioc a b))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume)] with s hs
  have hs' : s∈Icc a b := ⟨hs.1.le,hs.2⟩
  have ht' : t s=s := by dsimp [t];rw [min_eq_left hs'.2,max_eq_right hs'.1]
  have hsJ := mem_of_mem_nhds (hJ s hs')
  have hEq (y : Y) : M (s,y)=U s y := by
    have H' := actual_material_adjoint μ hβ e (h s) (he s hsJ)
      (Filter.mem_of_superset (hJ s hs') (fun r hr=>hlen r hr)) B (hB.differentiable one_ne_zero) N hN y
    rw [(time μ hβ e (h s) (he s hsJ) B N y).deriv] at H'
    change motion μ β (e (t s)) (h (t s)) N y+
      fderiv ℝ (residual μ β (e (t s)) B N) y (w (t s) y)=_
    rw [ht']
    exact H'
  rw [ColdStartV13.VisitCoefficientTransportEnergy.expect_density μ hb hβ (e s) (hlen s hsJ)]
  apply integral_congr_ae
  filter_upwards with y
  rw [hEq]
  apply congrArg (fun z:ℝ=>z*(U s y)^2)
  exact congrArg (fun t'=>Real.exp (ell μ β (normalizedRead β (e t') y))) ht'
end
end ColdStartV13.VisitTerminalMaterialMeas
#print axioms ColdStartV13.VisitTerminalMaterialMeas.native_cost
