import ColdStartV13.VisitCenterWasserstein
import ColdStartV13.GaussianObservationTwo

/-! Identify the exact two-observation source center read, not merely
its covariance, with the nonexpansive posterior blend. -/
namespace ColdStartV13.VisitCenterProjected

open MeasureTheory ProbabilityTheory GaussianConvolution
open ColdStartV13.TransportFromLSI ColdStartV13.VisitCenterWasserstein
open ColdStartV13.GaussianObservationTwo
open private moveAncillary radius_sq from ColdStartV13.GaussianObservationTwo

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def centerRead (x : E) (r g₁ g₂ : ℝ) (z : (E×E)×E) : E :=
  x+r • (g₁ • z.1.1+g₂ • z.1.2)

theorem center_read_projected (p : Measure E) [IsProbabilityMeasure p] (x : E)
    {r : ℝ} (hr : 0<r) (g₁ g₂ : ℝ) :
    (pairObservationJoint p x r g₁ g₂).map (centerRead x r g₁ g₂) =
      centerChannel p x r (g₁^2+g₂^2) := by
  let b := gainNorm g₁ g₂
  let s := noiseScale g₁ g₂
  let c := rowCos g₁ g₂
  let d := rowSin g₁ g₂
  let P := GaussianObservation.linearObservationJoint p x r b s
  let γ := stdGaussian E
  let Y := GaussianObservation.shiftedCenter x r b
  let J := fun z : (E×E)×E => (rotate c d z.1,z.2)
  let A : (E×E)×E → (E×E)×E := moveAncillary
  have hJ : Measurable J := ((rotate c d).continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A := by unfold A moveAncillary; fun_prop
  have hY : Measurable Y := by unfold Y GaussianObservation.shiftedCenter; fun_prop
  have hR : Measurable (centerRead x r g₁ g₂) := by unfold centerRead; fun_prop
  have hfold : (centerRead x r g₁ g₂ ∘ J) ∘ A = Y ∘ (Prod.fst ∘ Prod.fst) := by
    funext z
    change centerRead x r g₁ g₂ (J (A z)) = Y z.1.1
    unfold centerRead J A moveAncillary
    rw [← backProjection_center]
    change (Y (backProjection g₁ g₂ (rotate c d (z.1.1,z.2)))) = Y z.1.1
    unfold backProjection
    rw [rotate_inverse c d (row_unit g₁ g₂)]
  rw [pairObservationJoint_eq_rotate_scalar p x g₁ g₂ hr]
  change (((P.prod γ).map A).map J).map (centerRead x r g₁ g₂) = _
  rw [Measure.map_map hR hJ,Measure.map_map (hR.comp hJ) hA,hfold]
  change (P.prod γ).map ((Y ∘ (Prod.fst : E×E→E)) ∘ Prod.fst) = _
  rw [← Measure.map_map (hY.comp measurable_fst) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  let F : E×E → E×E := fun z => (GaussianObservation.channelMean x r b z.1+s • z.2,z.1)
  have hF : Measurable F := by unfold F GaussianObservation.channelMean; fun_prop
  change (((posterior p r x).prod γ).map F).map (Y ∘ Prod.fst) = _
  rw [Measure.map_map (hY.comp measurable_fst) hF]
  have hEq : (Y ∘ Prod.fst) ∘ F =
      (fun z : E×E => blend (b^2) (r*Real.sqrt (b^2*(1-b^2))) x z.1 z.2) := by
    funext z
    change x+(r*b) • ((b/r) • (z.1-x)+s • z.2) =
      blend (b^2) (r*Real.sqrt (b^2*(1-b^2))) x z.1 z.2
    have hb : 0≤b := Real.sqrt_nonneg _
    unfold blend
    rw [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb]
    change x+(r*b) • ((b/r) • (z.1-x)+s • z.2) =
      (1-b^2) • x+b^2 • z.1+(r*(b*s)) • z.2
    have hm : r*b*(b/r)=b^2 := by field_simp [hr.ne']
    rw [smul_add,smul_smul,smul_smul,hm,smul_sub,sub_smul,one_smul,mul_assoc r b s]
    abel
  rw [hEq]
  unfold centerChannel blendLaw
  rw [show b^2=g₁^2+g₂^2 from radius_sq g₁ g₂]

theorem source_center_nonexpansive [Nontrivial E] {U : E→ℝ} {κ a r g₁ g₂ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hg : g₁^2+g₂^2≤1) (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (x y : E) :
    let p := ColdStartV13.GibbsCurvature.gibbs (ColdStartV13.GibbsCurvature.scaledPotential U a)
    primalHalfW2Sq ((pairObservationJoint p x r g₁ g₂).map (centerRead x r g₁ g₂))
        ((pairObservationJoint p y r g₁ g₂).map (centerRead y r g₁ g₂)) ≤
      ENNReal.ofReal (halfQuadraticCost x y) := by
  intro p
  open ColdStartV13.GibbsCurvature in
  have hp : IsProbabilityMeasure p :=
    gibbs_probability (scaled_integrable ha (gibbs_integrable_of_mode (by positivity : 0<κ⁻¹)
      hsc hd.continuous x₀ hmode))
  let := hp
  rw [center_read_projected p x hr,center_read_projected p y hr]
  exact center_channel_nonexpansive hk ha hr hr1 (by positivity) hg hsc hd hLip x₀ hmode x y

end
end ColdStartV13.VisitCenterProjected
