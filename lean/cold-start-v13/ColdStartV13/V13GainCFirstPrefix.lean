import ColdStartV13.V13GainCFirstIntegral
import ColdStartV13.V13GainCFirstSandwich

/-!
# First true gain-prefix inverse Gaussian split

The derivative acts on the actual signed Bochner prefix of dg B.
The endpoint radius stays fixed when differentiating the spatial
argument, as in Appendix A. Only the primitive B jets supply
bounds; D J is computed by the bounded-inverse rule.
-/
namespace ColdStartV13.V13GainCFirstPrefix

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstIntegral ColdStartV13.V13GainCFirstSandwich
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainBoundedInverse
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 900000 in
/-- Exact J=(I−r∫dg B)⁻¹ first-cut rule, all prefix times included.
The spatial first-jet input is a tensor split, rather than a
pointwise directional bound incorrectly summed over Gaussian axes. -/
theorem firstCuts_prefixInverse {μ : Measure ℝ} {r a ρ b d : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (ha : 0≤a) (ha₁ : a≤1/128) (hb : 0≤b) (_hd : 0≤d)
    (dg : ℝ→Endo I) (B : ℝ→V I→Endo I) (s : ℝ)
    (hdg : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) μ)
    (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    (hB₀ : ∀ t y,‖B t y‖≤32*a*r)
    (hB : ∀ t,Differentiable ℝ (B t))
    (hB₁ : ∀ y t,firstCuts ρ (B t) y b)
    (hBD : ∀ y t,‖fderiv ℝ (B t) y‖≤d)
    (hBm : ∀ y,StronglyMeasurable (fun t=>B t y))
    (hBDm : ∀ y,StronglyMeasurable (fun t=>fderiv ℝ (B t) y))
    (x : V I) :
    Differentiable ℝ (fun y=>prefixInverse μ r dg (fun t=>B t y) s) ∧
    firstCuts ρ (fun y=>prefixInverse μ r dg (fun t=>B t y) s) x (8*b) := by
  let ν := μ.restrict (Iic s)
  let F (y : V I) (t : ℝ) := (dg t).comp (B t y)
  let L (t : ℝ) := compL ℝ (V I) (V I) (V I) (dg t)
  let D (y : V I) (t : ℝ) := (L t).comp (fderiv ℝ (B t) y)
  let U := fun y=>prefixOperator μ r dg (fun t=>B t y) s
  let P := fun y=>∫ t,F y t ∂ν
  have hL : StronglyMeasurable L :=
    (compL ℝ (V I) (V I) (V I)).continuous.comp_stronglyMeasurable hdg
  have hF (y : V I) : StronglyMeasurable (F y) :=
    (compL ℝ (V I) (V I) (V I)).continuous₂.comp_stronglyMeasurable (hdg.prodMk (hBm y))
  have hD (y : V I) : StronglyMeasurable (D y) :=
    (compL ℝ (V I) (Endo I) (Endo I)).continuous₂.comp_stronglyMeasurable
      (hL.prodMk (hBDm y))
  have hLnorm (t : ℝ) : ‖L t‖≤‖dg t‖ :=
    ((compL ℝ (V I) (V I) (V I)).le_opNorm (dg t)).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (norm_compL_le ℝ (V I) (V I) (V I)) (norm_nonneg _)))
  have hDom (t : ℝ) (y : V I) : ‖D y t‖≤‖dg t‖*d :=
    (opNorm_comp_le _ _).trans (mul_le_mul (hLnorm t) (hBD y t) (norm_nonneg _) (norm_nonneg _))
  have hDer (y : V I) (t : ℝ) : HasFDerivAt (fun z=>F z t) (D y t) y :=
    (L t).hasFDerivAt.comp y (hB t y).hasFDerivAt
  have hI (y : V I) : Integrable (F y) ν :=
    (hi.restrict.mul_const _).mono' (hF y).aestronglyMeasurable
      (Eventually.of_forall fun t=>(opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hB₀ t y) (norm_nonneg _)))
  have hCuts (y : V I) (t : ℝ) : twoCuts (jacobianCoeff (ρ • D y t)) (‖dg t‖*b) := by
    have h := firstCuts_comp ρ (differentiableAt_const (dg t)) (hB t y)
      (norm_nonneg _) (show 0≤32*a*r by positivity) (le_refl (0:ℝ)) hb
      le_rfl (hB₀ t y) (firstCuts_const (dg t) y ρ) (hB₁ y t)
    rw [firstCuts,(hDer y t).fderiv,zero_mul,add_zero] at h
    exact h
  have hDom' : ∀ᵐ t ∂ν,∀ y∈(univ : Set (V I)),‖D y t‖≤‖dg t‖*d :=
    Eventually.of_forall fun t y _=>hDom t y
  have hDer' : ∀ᵐ t ∂ν,∀ y∈(univ : Set (V I)),HasFDerivAt (fun z=>F z t) (D y t) y :=
    Eventually.of_forall fun t y _=>hDer y t
  have hP : Differentiable ℝ P := fun y=>
    differentiableAt_path_integral F D y univ_mem
      (Eventually.of_forall fun x=>(hF x).aestronglyMeasurable) (hI y)
      (hD y).aestronglyMeasurable _ (hi.restrict.mul_const d) hDom' hDer'
  have hP₁ : firstCuts ρ P x (∫ t,‖dg t‖*b ∂ν) :=
    firstCuts_integral F D x ρ univ_mem
      (Eventually.of_forall fun x=>(hF x).aestronglyMeasurable) (hI x)
      (hD x).aestronglyMeasurable _ (hi.restrict.mul_const d) hDom' hDer'
      _ (hi.restrict.mul_const b) (Eventually.of_forall (hCuts x))
  have hbnd : (∫ t,‖dg t‖*b ∂ν)≤2*b := by
    rw [integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ hb
    exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _=>norm_nonneg _) hi).trans hm
  have hU : Differentiable ℝ U := hP.const_smul r
  have hU₁ : firstCuts ρ U x (2*b) := by
    have h := firstCuts_smul (hP x) hP₁ r
    have hle : |r| * (∫ t,‖dg t‖*b ∂ν)≤2*b := by
      rw [abs_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_left hbnd hr).trans
        (mul_le_of_le_one_left (by positivity) hr₁)
    exact twoCuts_mono hle h
  have hU₀ (y : V I) : ‖U y‖≤1/2 := calc
    _ ≤ r*(32*a*r)*2 := prefixOperator_norm_le hr (by positivity) dg (fun t=>B t y) s hi hm
      (fun t=>hB₀ t y) (hF y).aestronglyMeasurable
    _ ≤ 1*(32*(1/128:ℝ)*1)*2 := by gcongr
    _ = _ := by norm_num
  have hJ : Differentiable ℝ (J U) := fun y=>
    (differentiableAt_inverse (𝕜:=ℝ) (isUnit_one_sub_of_norm_lt_one
      ((hU₀ y).trans_lt (by norm_num)))).comp y ((differentiableAt_const (1:Endo I)).sub (hU y))
  refine ⟨hJ,?_⟩
  change firstCuts ρ (J U) x (8*b)
  simpa only [show 4*(2*b)=8*b by ring] using firstCuts_inverse U hU hU₀ ρ x
    (show 0≤2*b by positivity) hU₁

end
end ColdStartV13.V13GainCFirstPrefix
