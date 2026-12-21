import ColdStartV13.HeatReferenceCurvature
import ColdStartV13.ForceTestedFrechet
import ColdStartV13.V13PosteriorForce
import ColdStartV13.V0808InitialHeldScheduledCEFace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The exact translated heat reference in H. Diagonal thermal
curvature controls the whole Hessian and its first derivative grows at
most linearly, with no moment premise or alternative reference law. -/
namespace ColdStartV13.V0808DirectT4ClockHeatReference
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped NNReal ContDiff RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.GibbsCurvature (scaledPotential scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
open private prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def P (D : Inputs d) (t : ℝ) (x : X) : ℝ :=
  -Real.log (density D.reference (1-t^2) x)

def translated (D : Inputs d) (t : ℝ) (q : D.Erased×X) : X :=
  q.2+t • D.rootMap.adjoint q.1

/-- PSD diagonal bounds suffice for this full operator bound. On unit
u,v, nonnegativity at u-v bounds the cross term by half the two
diagonal bounds. -/
private theorem hessian_norm (F : X→ℝ) (hF : ContDiff ℝ 2 F) (x : X) {K : ℝ} (hK : 0≤K)
    (hD : ∀ v,0≤fderiv ℝ (fderiv ℝ F) x v v ∧
      fderiv ℝ (fderiv ℝ F) x v v≤K*‖v‖^2) :
    ‖fderiv ℝ (fderiv ℝ F) x‖≤K := by
  let H := fderiv ℝ (fderiv ℝ F) x
  let T := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp H
  have hT (u v : X) : inner ℝ (T u) v=H u v := toDual_symm_apply
  have hS (u v : X) : H u v=H v u :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)) u v
  have hTN : ‖T‖≤K := by
    apply opNorm_le_of_re_inner_le hK
    intro u v hu hv
    change inner ℝ (T u) v≤K
    rw [hT]
    have hn : 0≤H u u-H v u-(H u v-H v v) := by
      simpa only [map_sub,sub_apply] using (hD (u-v)).1
    have huu : H u u≤K := by simpa only [hu,one_pow,mul_one] using (hD u).2
    have hvv : H v v≤K := by simpa only [hv,one_pow,mul_one] using (hD v).2
    linarith only [hn,huu,hvv,hS u v]
  apply H.opNorm_le_bound hK
  intro u
  have hn : ‖T u‖=‖H u‖ := (toDual ℝ X).symm.norm_map (H u)
  rw [←hn]
  exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hTN (norm_nonneg u))

theorem thermal (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ContDiff ℝ 2 (P D t) ∧ ∃ K : ℝ,0≤K ∧ ∀ x,
      ‖fderiv ℝ (fderiv ℝ (P D t)) x‖≤K ∧
      ∀ z,0≤fderiv ℝ (fderiv ℝ (P D t)) x z z := by
  let C := D.C
  let r := 1-t^2
  have hr : 0<r := by
    dsimp only [r]
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let U := scaledPotential C.U C.a
  let a₀ : NNReal := ⟨C.a,C.pars.1.le⟩
  let m := C.a*C.κ⁻¹
  have hκ : 0<C.κ := zero_lt_one.trans_le C.hk
  have hm : 0<m := mul_pos C.pars.1 (inv_pos.mpr hκ)
  have hmL : m≤C.a := mul_le_of_le_one_right C.pars.1.le (inv_le_one_of_one_le₀ C.hk)
  let T : X→L[ℝ]X := Real.sqrt C.a • ContinuousLinearMap.id ℝ X
  have hUC : ContDiff ℝ 1 U := by
    change ContDiff ℝ 1 (C.U ∘ T)
    exact C.hU.comp T.contDiff
  have hUSC : StrongConvexOn univ m U := scaled_strongConvexOn C.pars.1.le C.hsc
  have hUL : LipschitzWith a₀ (fderiv ℝ U) :=
    prior_scaled_lipschitz (C.hU.differentiable one_ne_zero) a₀ C.hlip
  have hLip (x y : X) : ‖fderiv ℝ U x-fderiv ℝ U y‖≤C.a*‖x-y‖ := by
    have h := hUL.dist_le_mul x y
    change dist (fderiv ℝ U x) (fderiv ℝ U y)≤C.a*dist x y at h
    simpa only [dist_eq_norm] using h
  have hZ : Integrable (fun x=>Real.exp (-U x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode (inv_pos.mpr hκ)
      C.hsc C.hU.continuous C.x₀ C.hmode)
  obtain ⟨hC,hH⟩ := HeatReferenceCurvature.heat_hessian_bounds hm hmL hr
    hUSC (hUC.differentiable one_ne_zero) hLip hZ
  have hP : ContDiff ℝ 2 (P D t) := hC
  let K := C.a/(1+C.a*r)
  have hK : 0≤K := by dsimp only [K]; positivity [C.pars.1]
  refine ⟨hP,K,hK,fun x=>?_⟩
  have hBounds (z : X) :
      0≤fderiv ℝ (fderiv ℝ (P D t)) x z z ∧
        fderiv ℝ (fderiv ℝ (P D t)) x z z≤K*‖z‖^2 :=
    ⟨le_trans (by positivity [hm,hr] : 0≤(m/(1+m*r))*‖z‖^2) (hH x z).1,
      (hH x z).2⟩
  exact ⟨hessian_norm (P D t) hP x hK hBounds,fun z=>(hBounds z).1⟩

private theorem reads (D : Inputs d) {t : ℝ} (hP : ContDiff ℝ 2 (P D t)) (a : D.Erased) :
    ContDiff ℝ 2 (D.heatField t a) ∧
      (fderiv ℝ (D.heatField t a)=fun x=>fderiv ℝ (P D t) (translated D t (a,x))) ∧
      (fderiv ℝ (fderiv ℝ (D.heatField t a))=
        fun x=>fderiv ℝ (fderiv ℝ (P D t)) (translated D t (a,x))) := by
  let B := t • D.rootMap.adjoint a
  let R := fun x : X=>x+B
  have hA (x : X) : HasFDerivAt R (ContinuousLinearMap.id ℝ X) x :=
    (hasFDerivAt_id x).add_const B
  have hJ : ContDiff ℝ 2 (D.heatField t a) := by
    change ContDiff ℝ 2 (P D t ∘ R)
    exact hP.comp (contDiff_id.add contDiff_const)
  have hJ₁ : fderiv ℝ (D.heatField t a)=fun x=>fderiv ℝ (P D t) (R x) := by
    funext x
    have h := (hP.differentiable (by norm_num) (R x)).hasFDerivAt.comp x (hA x)
    exact h.fderiv.trans (ContinuousLinearMap.comp_id _)
  refine ⟨hJ,hJ₁,?_⟩
  rw [hJ₁]
  funext x
  have h := ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one (R x)).hasFDerivAt.comp x (hA x)
  exact h.fderiv.trans (ContinuousLinearMap.comp_id _)

/-- Same heat Hessian on all erased sides; the uniform gradient is
linear jointly in the erased coordinate and the spatial read. -/
theorem actual (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    ∃ K : ℝ,0≤K ∧ ∀ a : D.Erased,
      ContDiff ℝ 2 (D.heatField t a) ∧
      (∀ x z,0≤fderiv ℝ (fderiv ℝ (D.heatField t a)) x z z) ∧
      ∀ x,‖fderiv ℝ (D.heatField t a) x‖≤K*(1+‖a‖+‖x‖) ∧
        ‖fderiv ℝ (fderiv ℝ (D.heatField t a)) x‖≤K := by
  obtain ⟨hP,K,hK,hH⟩ := thermal D ht
  let Kpos : NNReal := ⟨K,hK⟩
  have hLip : LipschitzWith Kpos (fderiv ℝ (P D t)) :=
    lipschitzWith_of_nnnorm_fderiv_le
      ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one)
      (fun x=>NNReal.coe_le_coe.mp (hH x).1)
  let C := ‖fderiv ℝ (P D t) 0‖
  let L := t*‖D.rootMap.adjoint‖
  let B := C+K+K*L
  have hC : 0≤C := norm_nonneg _
  have hL : 0≤L := mul_nonneg ht.1 (norm_nonneg _)
  have hKL : 0≤K*L := mul_nonneg hK hL
  have hB : 0≤B := add_nonneg (add_nonneg hC hK) hKL
  have hCB : C≤B := by dsimp only [B]; linarith only [hK,hKL]
  have hKB : K≤B := by dsimp only [B]; linarith only [hC,hKL]
  have hLB : K*L≤B := by dsimp only [B]; linarith only [hC,hK]
  refine ⟨B,hB,fun a=>?_⟩
  obtain ⟨hJ,hJ₁,hJ₂⟩ := reads D hP a
  refine ⟨hJ,fun x z=>?_,fun x=>?_⟩
  · rw [hJ₂]
    exact (hH (translated D t (a,x))).2 z
  rw [hJ₂,hJ₁]
  let y := translated D t (a,x)
  have hShift : ‖t • D.rootMap.adjoint a‖≤L*‖a‖ := by
    calc
      _ = t*‖D.rootMap.adjoint a‖ := by rw [norm_smul,Real.norm_of_nonneg ht.1]
      _ ≤ t*(‖D.rootMap.adjoint‖*‖a‖) :=
        mul_le_mul_of_nonneg_left (D.rootMap.adjoint.le_opNorm a) ht.1
      _ = _ := by dsimp only [L]; ring
  have hy : ‖y‖≤‖x‖+L*‖a‖ :=
    (norm_add_le x (t • D.rootMap.adjoint a)).trans (add_le_add_right hShift ‖x‖)
  have hD : ‖fderiv ℝ (P D t) y-fderiv ℝ (P D t) 0‖≤K*‖y‖ := by
    have h := hLip.dist_le_mul y 0
    change dist (fderiv ℝ (P D t) y) (fderiv ℝ (P D t) 0)≤K*dist y 0 at h
    simpa only [dist_eq_norm,sub_zero] using h
  refine ⟨?_,(hH y).1.trans hKB⟩
  calc
    ‖fderiv ℝ (P D t) y‖ ≤ ‖fderiv ℝ (P D t) y-fderiv ℝ (P D t) 0‖+C := by
      simpa only [sub_add_cancel,C] using
        norm_add_le (fderiv ℝ (P D t) y-fderiv ℝ (P D t) 0) (fderiv ℝ (P D t) 0)
    _ ≤ K*(‖x‖+L*‖a‖)+C := add_le_add_left
      (hD.trans (mul_le_mul_of_nonneg_left hy hK)) _
    _ = C+(K*L)*‖a‖+K*‖x‖ := by ring
    _ ≤ B+B*‖a‖+B*‖x‖ := add_le_add
      (add_le_add hCB (mul_le_mul_of_nonneg_right hLB (norm_nonneg a)))
      (mul_le_mul_of_nonneg_right hKB (norm_nonneg x))
    _ = B*(1+‖a‖+‖x‖) := by ring

theorem fixed_side (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (a : D.Erased) :
    let J := D.heatField t a
    ContDiff ℝ 2 J ∧ (∀ x z,0≤fderiv ℝ (fderiv ℝ J) x z z) ∧
      ∃ K : ℝ,0≤K ∧ ∀ x,
        ‖fderiv ℝ J x‖≤K*(1+‖x‖) ∧ ‖fderiv ℝ (fderiv ℝ J) x‖≤K := by
  intro J
  obtain ⟨B,hB,h⟩ := actual D ht
  obtain ⟨hJ,hPSD,hG⟩ := h a
  let K := B*(1+‖a‖)
  have hK : 0≤K := by dsimp only [K]; positivity
  have hMain (x : X) : 1+‖a‖+‖x‖≤(1+‖a‖)*(1+‖x‖) := by
    nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg x)]
  have hBK : B≤K := le_mul_of_one_le_right hB (le_add_of_nonneg_right (norm_nonneg a))
  refine ⟨hJ,hPSD,K,hK,fun x=>⟨?_,(hG x).2.trans hBK⟩⟩
  exact ((hG x).1.trans (mul_le_mul_of_nonneg_left (hMain x) hB)).trans_eq
    (by dsimp only [K]; ring)

theorem joint_measurable (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    Measurable (fun q : D.Erased×X=>D.heatField t q.1 q.2) ∧
    Measurable (fun q : D.Erased×X=>fderiv ℝ (D.heatField t q.1) q.2) ∧
    Measurable (fun q : D.Erased×X=>fderiv ℝ (fderiv ℝ (D.heatField t q.1)) q.2) := by
  have hP := (thermal D ht).1
  have hT : Continuous (translated D t) :=
    continuous_snd.add ((D.rootMap.adjoint.continuous.comp continuous_fst).const_smul t)
  have h0 : Continuous (fun q : D.Erased×X=>D.heatField t q.1 q.2) :=
    hP.continuous.comp hT
  have h1 : (fun q : D.Erased×X=>fderiv ℝ (D.heatField t q.1) q.2)=
      (fderiv ℝ (P D t)) ∘ translated D t :=
    funext (fun q=>congrFun (reads D hP q.1).2.1 q.2)
  have h2 : (fun q : D.Erased×X=>fderiv ℝ (fderiv ℝ (D.heatField t q.1)) q.2)=
      fderiv ℝ (fderiv ℝ (P D t)) ∘ translated D t :=
    funext (fun q=>congrFun (reads D hP q.1).2.2 q.2)
  rw [h1,h2]
  exact ⟨h0.measurable,((hP.continuous_fderiv (by norm_num)).comp hT).measurable,
    (((hP.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)).comp hT).measurable⟩

end
end ColdStartV13.V0808DirectT4ClockHeatReference
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHeatReference.thermal
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHeatReference.actual
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHeatReference.fixed_side
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockHeatReference.joint_measurable
