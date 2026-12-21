import ColdStartV13.V13GainCFirstIntegral
import ColdStartV13.V13GainCOrderedPhysical

/-!
# Strong measurability of the true differentiated prefix and C
integrand

The derivative family is not assumed measurable. It is assembled
from the actual force Jacobian derivative, a cutoff product
integral, the bounded inverse, and the exact composition rule.
-/
namespace ColdStartV13.V13GainCFirstMeas

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstIntegral ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainBoundedInverse
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable from ColdStartV13.V13GainCOrderedPhysical
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I]

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

theorem prefix_integral_stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [SFinite μ] {F : ℝ→E}
    (hF : StronglyMeasurable F) :
    StronglyMeasurable (fun s : ℝ=>∫ t in Iic s,F t ∂μ) := by
  let cut := {p : ℝ×ℝ | p.2≤p.1}
  have hc : MeasurableSet cut := measurableSet_le measurable_snd measurable_fst
  have hFs : StronglyMeasurable (cut.indicator (fun p=>F p.2)) :=
    (hF.comp_measurable measurable_snd).indicator hc
  have hI := hFs.integral_prod_right' (ν:=μ)
  have hEq (s : ℝ) : (∫ t in Iic s,F t ∂μ) =
      ∫ t,cut.indicator (fun p=>F p.2) (s,t) ∂μ := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>rfl
  simp_rw [hEq]
  exact hI

theorem sm_fderiv_comp {F G : ℝ→V I→Endo I} (x : V I)
    (hf : ∀ t,DifferentiableAt ℝ (F t) x) (hg : ∀ t,DifferentiableAt ℝ (G t) x)
    (hFm : StronglyMeasurable (fun t=>F t x)) (hGm : StronglyMeasurable (fun t=>G t x))
    (hFDm : StronglyMeasurable (fun t=>fderiv ℝ (F t) x))
    (hGDm : StronglyMeasurable (fun t=>fderiv ℝ (G t) x)) :
    StronglyMeasurable (fun t=>fderiv ℝ (fun y=>(F t y).comp (G t y)) x) := by
  let L := compL ℝ (V I) (V I) (V I)
  let R : Endo I→L[ℝ]Endo I→L[ℝ]Endo I := L.flip
  have hl := ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator
    (L.continuous.comp_stronglyMeasurable hFm) hGDm
  have hr := ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator
    (R.continuous.comp_stronglyMeasurable hGm) hFDm
  simp_rw [fderiv_clm_comp (hf _) (hg _)]
  change StronglyMeasurable
    ((fun t=>(L (F t x)).comp (fderiv ℝ (G t) x))+
      (fun t=>(R (G t x)).comp (fderiv ℝ (F t) x)))
  exact hl.add hr

variable [DecidableEq I]

omit [DecidableEq I] in
theorem sm_fderiv_adjoint {F : ℝ→V I→Endo I} (x : V I)
    (hf : ∀ t,DifferentiableAt ℝ (F t) x)
    (hFDm : StronglyMeasurable (fun t=>fderiv ℝ (F t) x)) :
    StronglyMeasurable (fun t=>fderiv ℝ (fun y=>(F t y).adjoint) x) := by
  have h (t : ℝ) : fderiv ℝ (fun y=>(F t y).adjoint) x =
      (realAdjoint (I:=I)).comp (fderiv ℝ (F t) x) :=
    ((realAdjoint (I:=I)).hasFDerivAt.comp x (hf t).hasFDerivAt).fderiv
  simp_rw [h]
  exact ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator stronglyMeasurable_const hFDm

omit [DecidableEq I] in
/-- Correct differentiation of the varying family of prefix inverses.
Their derivatives are measurable in prefix time, with no family
measurability premise on J or J'. -/
theorem sm_fderiv_prefixInverse {μ : Measure ℝ} [SFinite μ] {r b d : ℝ}
    (_hb : 0≤b) (_hd : 0≤d) (dg : ℝ→Endo I) (B : ℝ→V I→Endo I)
    (hdg : StronglyMeasurable dg) (hi : Integrable (fun t=>‖dg t‖) μ)
    (hB : ∀ t,Differentiable ℝ (B t))
    (hB₀ : ∀ t y,‖B t y‖≤b)
    (hBD : ∀ y t,‖fderiv ℝ (B t) y‖≤d)
    (hBm : ∀ y,StronglyMeasurable (fun t=>B t y))
    (hBDm : ∀ y,StronglyMeasurable (fun t=>fderiv ℝ (B t) y))
    (hU₀ : ∀ s y,‖prefixOperator μ r dg (fun t=>B t y) s‖<1)
    (x : V I) :
    StronglyMeasurable (fun s=>fderiv ℝ
      (fun y=>prefixInverse μ r dg (fun t=>B t y) s) x) := by
  let U (s : ℝ) (y : V I) := prefixOperator μ r dg (fun t=>B t y) s
  let JJ (s : ℝ) (y : V I) := prefixInverse μ r dg (fun t=>B t y) s
  let F (y : V I) (t : ℝ) := (dg t).comp (B t y)
  let L (t : ℝ) := compL ℝ (V I) (V I) (V I) (dg t)
  let D (y : V I) (t : ℝ) := (L t).comp (fderiv ℝ (B t) y)
  have hL : StronglyMeasurable L :=
    (compL ℝ (V I) (V I) (V I)).continuous.comp_stronglyMeasurable hdg
  have hF (y : V I) : StronglyMeasurable (F y) :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg (hBm y)
  have hD (y : V I) : StronglyMeasurable (D y) :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator (hL) (hBDm y)
  have hLnorm (t : ℝ) : ‖L t‖≤‖dg t‖ :=
    ((compL ℝ (V I) (V I) (V I)).le_opNorm (dg t)).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
        (norm_compL_le ℝ (V I) (V I) (V I)) (norm_nonneg _)))
  have hDom (t : ℝ) (y : V I) : ‖D y t‖≤‖dg t‖*d :=
    (opNorm_comp_le _ _).trans (mul_le_mul (hLnorm t) (hBD y t) (norm_nonneg _) (norm_nonneg _))
  have hDer (y : V I) (t : ℝ) : HasFDerivAt (fun z=>F z t) (D y t) y :=
    (L t).hasFDerivAt.comp y (hB t y).hasFDerivAt
  have hI (s : ℝ) (y : V I) : Integrable (F y) (μ.restrict (Iic s)) :=
    (hi.restrict.mul_const b).mono' (hF y).aestronglyMeasurable
      (Eventually.of_forall fun t=>(opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hB₀ t y) (norm_nonneg _)))
  have hdiff (s : ℝ) (y : V I) : HasFDerivAt (U s)
      (r • ∫ t in Iic s,D y t ∂μ) y := by
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ:=μ.restrict (Iic s)) (F:=F) (F':=D) (x₀:=y)
      (s:=univ) (bound:=fun t=>‖dg t‖*d) univ_mem
      (Eventually.of_forall fun x=>(hF x).aestronglyMeasurable) (hI s y)
      (hD y).aestronglyMeasurable
      (Eventually.of_forall fun t z _=>hDom t z) (hi.restrict.mul_const d)
      (Eventually.of_forall fun t z _=>hDer z t)
    exact h.const_smul r
  have hUD : StronglyMeasurable (fun s=>fderiv ℝ (U s) x) := by
    simp_rw [(hdiff _ x).fderiv]
    exact (prefix_integral_stronglyMeasurable (μ:=μ) (hD x)).const_smul r
  have hJ : StronglyMeasurable (fun s=>JJ s x) :=
    ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable r dg
      (fun t=>B t x) hdg (hBm x) (fun s=>hU₀ s x)
  let Ls := compL ℝ (V I) (V I) (V I)
  let R : Endo I→L[ℝ]Endo I→L[ℝ]Endo I := Ls.flip
  have Lj := Ls.continuous.comp_stronglyMeasurable hJ
  have Rj := R.continuous.comp_stronglyMeasurable hJ
  have H := ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator Rj
    (ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator Lj hUD)
  have hEq (s : ℝ) : fderiv ℝ (JJ s) x =
      (R (JJ s x)).comp ((Ls (JJ s x)).comp (fderiv ℝ (U s) x)) := by
    ext1 v
    exact J_first (U s) (fun y=>(hdiff s y).differentiableAt) (hU₀ s) x v
  simpa only [JJ,hEq] using H

end
end ColdStartV13.V13GainCFirstMeas
