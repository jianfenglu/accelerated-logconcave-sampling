import ColdStartV13.V13GainCFirstAssemble
import ColdStartV13.V13GainCFirstEnvelope
import ColdStartV13.V13GainCFirstMeas

/-!
# Close the Bochner domination and measurability premises of the
first angular C assembly from actual J and H row certificates.

The signed operator is never replaced by an absolute prefix.
Its absolute mass is used only in the two numerical envelopes.
-/
namespace ColdStartV13.V13GainCFirstIntegrand

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainCFirstCalculus ColdStartV13.V13GainCFirstSandwich
open ColdStartV13.V13GainCFirstIntegral ColdStartV13.V13GainCFirstAssemble
open ColdStartV13.V13GainCFirstEnvelope ColdStartV13.V13GainCFirstMeas
open private ColdStartV13.V13GainPhysicalC.skew_norm from ColdStartV13.V13GainPhysicalC
open private ColdStartV13.V13GainPhysicalC.skewRead_norm from ColdStartV13.V13GainPhysicalC
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 1600000 in
theorem angular_assembly_with_primitive_paths {μ : Measure ℝ} {r ρ L a : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hρ : 0<ρ) (ha : 0≤a) (ha₁ : a≤1/128) (hL : 2≤L)
    (M h : Endo I) (dg : ℝ→Endo I) (J H : ℝ→V I→Endo I)
    (hM : ‖M‖≤2/L) (hh : ‖h‖≤2/L)
    (hJ : ∀ t,Differentiable ℝ (J t)) (hH : ∀ t,Differentiable ℝ (H t))
    (hJ₀ : ∀ t y,‖J t y‖≤2) (hJ₁ : ∀ t y,firstCuts ρ (J t) y 128)
    (hH₀ : ∀ t y,‖H t y‖≤a) (hH₁ : ∀ t y,firstCuts ρ (H t) y (24*a))
    (hdg : StronglyMeasurable dg)
    (hJm : ∀ y,StronglyMeasurable (fun t=>J t y))
    (hJDm : ∀ y,StronglyMeasurable (fun t=>fderiv ℝ (J t) y))
    (hHm : ∀ y,StronglyMeasurable (fun t=>H t y))
    (hHDm : ∀ y,StronglyMeasurable (fun t=>fderiv ℝ (H t) y))
    (hi : Integrable (fun t=>‖dg t‖) μ) (hm : (∫ t,‖dg t‖ ∂μ)≤2) (x : V I) :
    DifferentiableAt ℝ (assembly μ r M h dg J H) x ∧
      firstCuts ρ (assembly μ r M h dg J H) x (L^10) := by
  have hLp : 0<L := by linarith
  let Dg := fun t=>(dg t).adjoint
  let Ha := fun _ : ℝ=>h.adjoint
  let R := fun t y=>(H t y).comp (Dg t)
  let R' := fun t y=>(H t y).comp (Ha t)
  let P := fun t y=>h.comp (R t y)
  let P' := fun t y=>(dg t).comp (R' t y)
  let S := fun t y=>skew h (dg t) (H t y)
  let Ja := fun t y=>(J t y).adjoint
  let Q := fun t y=>(S t y).comp (Ja t y)
  let F := fun t y=>skewRead (J t y) (S t y)
  have hdgm : StronglyMeasurable Dg :=
    ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hdg
  have hRam (y : V I) : StronglyMeasurable (fun t=>R t y) := ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator (hHm y) hdgm
  have hR'am (y : V I) : StronglyMeasurable (fun t=>R' t y) :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator (hHm y) stronglyMeasurable_const
  have hSm (y : V I) : StronglyMeasurable (fun t=>S t y) :=
    (ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator stronglyMeasurable_const (hRam y)).sub (ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg (hR'am y))
  have hJm' (y : V I) : StronglyMeasurable (fun t=>Ja t y) :=
    ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable (hJm y)
  have hQm (y : V I) : StronglyMeasurable (fun t=>Q t y) :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator (hSm y) (hJm' y)
  have hFm (y : V I) : StronglyMeasurable (fun t=>F t y) :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator (hJm y) (hQm y)
  have hRa (t : ℝ) : Differentiable ℝ (R t) := (hH t).clm_comp (differentiable_const _)
  have hRa' (t : ℝ) : Differentiable ℝ (R' t) := (hH t).clm_comp (differentiable_const _)
  have hp (t : ℝ) : Differentiable ℝ (P t) := (differentiable_const _).clm_comp (hRa t)
  have hp' (t : ℝ) : Differentiable ℝ (P' t) := (differentiable_const _).clm_comp (hRa' t)
  have hSd (t : ℝ) : Differentiable ℝ (S t) := (hp t).sub (hp' t)
  have hJd (t : ℝ) : Differentiable ℝ (Ja t) :=
    (realAdjoint (I:=I)).differentiable.comp (hJ t)
  have hQd (t : ℝ) : Differentiable ℝ (Q t) := (hSd t).clm_comp (hJd t)
  have hFd (t : ℝ) : Differentiable ℝ (F t) := (hJ t).clm_comp (hQd t)
  have hRdm (y : V I) : StronglyMeasurable (fun t=>fderiv ℝ (R t) y) :=
    sm_fderiv_comp y (fun t=>hH t y) (fun _=>differentiableAt_const _)
      (hHm y) hdgm (hHDm y)
      (by simpa only [show ∀ t, fderiv ℝ (fun _ : V I=>Dg t) y = 0 from
        fun t=> (hasFDerivAt_const (Dg t) y).fderiv] using
          (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ=>(0:Jacobian I))))
  have hRdm' (y : V I) : StronglyMeasurable (fun t=>fderiv ℝ (R' t) y) :=
    sm_fderiv_comp y (fun t=>hH t y) (fun _=>differentiableAt_const _)
      (hHm y) stronglyMeasurable_const (hHDm y)
      (by simpa only [show ∀ t, fderiv ℝ (fun _ : V I=>Ha t) y = 0 from
        fun t=> (hasFDerivAt_const (Ha t) y).fderiv] using
          (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ=>(0:Jacobian I))))
  have hSdm (y : V I) : StronglyMeasurable (fun t=>fderiv ℝ (S t) y) := by
    have hpM : StronglyMeasurable (fun t=>fderiv ℝ (P t) y) :=
      sm_fderiv_comp y (fun _=>differentiableAt_const _) (fun t=>hRa t y)
        stronglyMeasurable_const (hRam y)
        (by simpa only [show fderiv ℝ (fun _ : V I=>h) y=0 from
          (hasFDerivAt_const h y).fderiv] using
            (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ=>(0:Jacobian I)))) (hRdm y)
    have hpM' : StronglyMeasurable (fun t=>fderiv ℝ (P' t) y) :=
      sm_fderiv_comp y (fun _=>differentiableAt_const _) (fun t=>hRa' t y)
        hdg (hR'am y)
        (by simpa only [show ∀ t, fderiv ℝ (fun _ : V I=>dg t) y=0 from
          fun t=>(hasFDerivAt_const (dg t) y).fderiv] using
            (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ=>(0:Jacobian I)))) (hRdm' y)
    have he (t : ℝ) : fderiv ℝ (S t) y=fderiv ℝ (P t) y-fderiv ℝ (P' t) y :=
      ((hp t y).hasFDerivAt.sub (hp' t y).hasFDerivAt).fderiv
    simp_rw [he]
    change StronglyMeasurable ((fun t=>fderiv ℝ (P t) y) - (fun t=>fderiv ℝ (P' t) y))
    exact hpM.sub hpM' 
  have hJdm (y : V I) := sm_fderiv_adjoint y (fun t=>hJ t y) (hJDm y)
  have hQdm (y : V I) : StronglyMeasurable (fun t=>fderiv ℝ (Q t) y) :=
    sm_fderiv_comp y (fun t=>hSd t y) (fun t=>hJd t y) (hSm y) (hJm' y) (hSdm y) (hJdm y)
  have hFdm (y : V I) : StronglyMeasurable (fun t=>fderiv ℝ (F t) y) :=
    sm_fderiv_comp y (fun t=>hJ t y) (fun t=>hQd t y) (hJm y) (hQm y) (hJDm y) (hQdm y)
  let b := fun t=>2432*a/L*‖dg t‖
  have hS₁ (t : ℝ) (y : V I) : firstCuts ρ (S t) y (2*(2/L)*‖dg t‖*(24*a)) :=
    firstCuts_skew (hH t y) h (dg t) ha (by positivity) (by positivity) (norm_nonneg _)
      (hH₀ t y) (hH₁ t y) hh le_rfl
  have hS₀ (t : ℝ) (y : V I) : ‖S t y‖≤2*a*(2/L)*‖dg t‖ :=
    ColdStartV13.V13GainPhysicalC.skew_norm h _ _ ha (hH₀ t y) hh
  have hF₁ (t : ℝ) (y : V I) : firstCuts ρ (F t) y (b t) := by
    have hh' := firstCuts_skewRead (hJ t y) (hSd t y) (by norm_num : (0:ℝ)≤2)
      (show 0≤2*a*(2/L)*‖dg t‖ by positivity) (by norm_num : (0:ℝ)≤128)
      (show 0≤2*(2/L)*‖dg t‖*(24*a) by positivity)
      (hJ₀ t y) (hS₀ t y) (hJ₁ t y) (hS₁ t y)
    convert hh' using 1; first | rfl | (dsimp [b]; ring)
  have hDom : ∀ᵐ t ∂μ,∀ y∈(univ : Set (V I)),‖fderiv ℝ (F t) y‖≤(2432*a/L/ρ)*‖dg t‖ :=
    Eventually.of_forall fun t y _=>
      (derivative_norm_le_div_of_firstCuts hρ (show 0≤b t by dsimp [b]; positivity)
        (hF₁ t y)).trans_eq (by dsimp [b]; ring)
  have hInt : Integrable (fun t=>F t x) μ :=
    (hi.const_mul (16*a/L)).mono' (hFm x).aestronglyMeasurable
      (Eventually.of_forall fun t=>calc
        _ ≤ 4*‖S t x‖ := ColdStartV13.V13GainPhysicalC.skewRead_norm _ _ (hJ₀ t x)
        _ ≤ 4*(2*a*(2/L)*‖dg t‖) := mul_le_mul_of_nonneg_left (hS₀ t x) (by norm_num)
        _ = _ := by ring)
  have hP : DifferentiableAt ℝ (fun y=>∫ t,F t y ∂μ) x :=
    differentiableAt_path_integral (fun y t=>F t y) (fun y t=>fderiv ℝ (F t) y) x univ_mem
      (Eventually.of_forall fun y=>(hFm y).aestronglyMeasurable) hInt
      (hFdm x).aestronglyMeasurable _ (hi.const_mul (2432*a/L/ρ)) hDom
      (Eventually.of_forall fun t y _=>(hFd t y).hasFDerivAt)
  have hE : DifferentiableAt ℝ (fun y=>skewRead (J 1 y) M) x := by
    have hd : DifferentiableAt ℝ (fun y=>(J 1 y).adjoint) x :=
      (realAdjoint (I:=I)).differentiableAt.comp x (hJ 1 x)
    exact (hJ 1 x).clm_comp ((differentiableAt_const M).clm_comp hd)
  have hd : DifferentiableAt ℝ (fun y=>r^2 • ∫ t,F t y ∂μ) x := by
    change DifferentiableAt ℝ ((r^2) • fun y=>∫ t,F t y ∂μ) x
    exact hP.const_smul (r^2)
  refine ⟨hE.add hd,?_⟩
  exact firstCuts_angular_assembly x hr hr₁ ha ha₁ hL M h dg J H hM hh hJ hH
    (fun t=>hJ₀ t x) (fun t=>hJ₁ t x) (fun t=>hH₀ t x) (fun t=>hH₁ t x) hi hm univ_mem
    _ (Eventually.of_forall fun y=>(hFm y).aestronglyMeasurable) hInt
    (hFdm x).aestronglyMeasurable (hi.const_mul (2432*a/L/ρ)) hDom

end
end ColdStartV13.V13GainCFirstIntegrand
