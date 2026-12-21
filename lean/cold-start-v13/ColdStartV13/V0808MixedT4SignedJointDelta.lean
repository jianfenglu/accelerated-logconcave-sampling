import ColdStartV13.V0808MixedT4SignedDeltaJet
import ColdStartV13.V0808BorelSpatialJets

/-! Uniform linear Δ and first-jet growth on the original retained
carrier, including dependence on the erased argument. -/
namespace ColdStartV13.V0808MixedT4SignedJointDelta
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectT4ClockLowerCarrierJets (clean clean_carrier clean_eq)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta fitRead refRead)
open ColdStartV13.V0808MixedT4SignedDeltaJet (along fixed_carrier_face)
open ColdStartV13.VisitPositionMixedScore (siteGradient)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (primal)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

private theorem norm_prod_sum (x : X) {A : Type*} [SeminormedAddCommGroup A] (b : A) :
    ‖(x,b)‖≤‖x‖+‖b‖ := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨le_add_of_nonneg_right (norm_nonneg b),le_add_of_nonneg_left (norm_nonneg x)⟩

/-- Joint growth on the actual carried parameters, not a family of
uncontrolled constants indexed by the erased array. -/
theorem growth (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) :
    ∃ B : ℝ,0≤B ∧ ∀ b : D.Erased,peek D.spare ((0:X),b)=0 → ∀ z : S,
      ‖along D E t b z‖≤B*(1+‖b‖+‖z‖) ∧ ‖fderiv ℝ (along D E t b) z‖≤B := by
  let C := D.C
  let P : D.Ambient→L[ℝ]S :=
    (fst ℝ X D.Erased).prod (D.rootMap.adjoint.comp (snd ℝ X D.Erased))
  let F : S→X := fun z=>fitted C.frame C.p1 t z.1 z.2
  let fit : D.Ambient→X := F ∘ P ∘ E.symm
  let L : (X→L[ℝ]ℝ)→L[ℝ]X := primal
  let Q : S→L[ℝ]X := fst ℝ X X
  obtain ⟨_,hEi,K₁,_,hEP⟩ := V0808DirectT4ClockLowerRead.chart C ht D.root E he
  obtain ⟨K₀,hF⟩ := V0808MixedT4RawFittedLipschitz.actual C.frame C.p1 t
  let K : NNReal := K₀*(‖P‖₊*K₁)
  have hFit : LipschitzWith K fit := hF.comp (P.lipschitzWith.comp hEP.lip)
  have hFitC : ContDiff ℝ 1 fit := (V0808MixedT4SignedDeltaJet.fitted_C1 D t).comp
    (P.contDiff.comp (hEi.of_le (by norm_num)))
  obtain ⟨H,hH,hJ⟩ := V0808DirectT4ClockHeatReference.actual D ht
  let B : ℝ := K+‖fit 0‖+‖L‖*H+‖L‖*H*‖Q‖
  have hB : 0≤B := by dsimp only [B]; positivity
  refine ⟨B,hB,fun b hb z=>?_⟩
  let T : S→D.Ambient := fun s=>(s.1,b)
  let G := fit ∘ T
  let J := D.heatField t b
  let R : S→X := fun s=>L (fderiv ℝ J s.1)
  have hTC : ContDiff ℝ 1 T := contDiff_fst.prodMk contDiff_const
  have hTLip : LipschitzWith 1 T := by
    simpa only [max_self] using
      (LipschitzWith.prod_fst (α:=X) (β:=X)).prodMk (LipschitzWith.const' (K:=1) b)
  have hG : ContDiff ℝ 1 G := hFitC.comp hTC
  have hGLip : LipschitzWith K G := by simpa only [mul_one] using hFit.comp hTLip
  have hGD : ‖fderiv ℝ G z‖≤(K:ℝ) := (hG.differentiable_one z).hasFDerivAt.le_of_lipschitz hGLip
  have hFitValue : ‖fit (T z)‖≤‖fit 0‖+(K:ℝ)*(‖b‖+‖z‖) := by
    have hSub := hFit.norm_sub_le (T z) 0
    rw [sub_zero] at hSub
    have hP : ‖T z‖≤‖b‖+‖z‖ := by
      change ‖(z.1,b)‖≤‖b‖+‖z‖
      exact (norm_prod_sum z.1 b).trans (by linarith only [norm_fst_le z])
    have hTriangle : ‖fit (T z)‖≤‖fit (T z)-fit 0‖+‖fit 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (fit (T z)-fit 0) (fit 0)
    exact hTriangle.trans (by
      have h := hSub.trans (mul_le_mul_of_nonneg_left hP K.coe_nonneg)
      linarith only [h])
  have hRC : ContDiff ℝ 1 R := L.contDiff.comp
    (((hJ b).1.fderiv_right (m:=1) (by norm_num)).comp Q.contDiff)
  have hRD : ‖fderiv ℝ R z‖≤‖L‖*H*‖Q‖ := by
    have h := (L.hasFDerivAt.comp z
      ((((hJ b).1.fderiv_right (m:=1) (by norm_num)).differentiable_one (Q z)).hasFDerivAt.comp z Q.hasFDerivAt)).fderiv
    change fderiv ℝ R z=L.comp ((fderiv ℝ (fderiv ℝ J) (Q z)).comp Q) at h
    rw [h]
    calc
      _ ≤ ‖L‖*(‖fderiv ℝ (fderiv ℝ J) (Q z)‖*‖Q‖) := (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (((hJ b).2.2 (Q z)).2) (norm_nonneg Q)) (norm_nonneg L)
  have hRV : ‖R z‖≤‖L‖*H*(1+‖b‖+‖z‖) := by
    calc
      _ ≤ ‖L‖*‖fderiv ℝ J z.1‖ := L.le_opNorm _
      _ ≤ ‖L‖*(H*(1+‖b‖+‖z.1‖)) :=
        mul_le_mul_of_nonneg_left (((hJ b).2.2 z.1).1) (norm_nonneg L)
      _ ≤ _ := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by linarith only [norm_fst_le z]) (mul_nonneg (norm_nonneg L) hH)
  have hEq : along D E t b=R-G := by
    funext s
    change -(fitRead D E t (s.1,b))+refRead D t (s.1,b)=R s-G s
    have hAt : refRead D t (s.1,b)=R s := by
      unfold refRead
      rw [fixed_carrier_face D b hb s.1]
      rfl
    rw [hAt,show fitRead D E t (s.1,b)=G s from rfl]
    abel
  constructor
  · rw [hEq]
    change ‖R z-G z‖≤_
    refine (norm_sub_le _ _).trans ((add_le_add hRV hFitValue).trans ?_)
    let V : ℝ := 1+‖b‖+‖z‖
    have hV : 0≤V := by dsimp only [V]; positivity
    have h₀ : ‖L‖*H*V+(‖fit 0‖+(K:ℝ)*(‖b‖+‖z‖))≤
        ((K:ℝ)+‖fit 0‖+‖L‖*H)*V := by
      have hbb := mul_nonneg (norm_nonneg (fit 0)) (norm_nonneg b)
      have hbz := mul_nonneg (norm_nonneg (fit 0)) (norm_nonneg z)
      dsimp only [V]
      nlinarith only [K.coe_nonneg,hbb,hbz]
    exact h₀.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0≤‖L‖*H*‖Q‖ by positivity)) hV)
  · rw [hEq,((hRC.differentiable_one z).hasFDerivAt.sub (hG.differentiable_one z).hasFDerivAt).fderiv]
    refine (norm_sub_le _ _).trans ((add_le_add hRD hGD).trans ?_)
    dsimp only [B]
    linarith only [norm_nonneg (fit 0),mul_nonneg (norm_nonneg L) hH]

def Dclean (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (b : D.Erased) : S→X :=
  along D E t (clean D b)

private theorem measurable_comp_three {A B C F : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace F]
    (u : C→F) (v : B→C) (r : A→B) (mu : Measurable u) (mv : Measurable v)
    (mr : Measurable r) : Measurable (fun x=>u (v (r x))) :=
  mu.comp (mv.comp mr)

set_option maxHeartbeats 1800000 in
theorem delta_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) :
    Measurable (Function.uncurry (Dclean D E t)) ∧
    Measurable (fun q : D.Erased×S=>fderiv ℝ (Dclean D E t q.1) q.2) := by
  let b := fun q : D.Erased×S=>clean D q.1
  let s := fun q : D.Erased×S=>(q.2.1,b q)
  have hb : Measurable b := (clean D).continuous.measurable.comp measurable_fst
  have hs : Measurable s := measurable_snd.fst.prodMk hb
  obtain ⟨_,hEi,_⟩ := V0808DirectT4ClockLowerRead.chart D.C ht D.root E he
  let P : D.Ambient→L[ℝ]S :=
    (fst ℝ X D.Erased).prod (D.rootMap.adjoint.comp (snd ℝ X D.Erased))
  let L : (X→L[ℝ]ℝ)→L[ℝ]X := primal
  have hFit : Continuous (fitRead D E t) :=
    ((V0808MixedT4SignedDeltaJet.fitted_C1 D t).continuous.comp P.continuous).comp hEi.continuous
  have hJ := (V0808DirectT4ClockHeatReference.joint_measurable D ht).2.1
  have hM : Measurable (Function.uncurry (Dclean D E t)) := by
    have heq : Function.uncurry (Dclean D E t)=fun q=>
        -(fitRead D E t (s q))+L (fderiv ℝ (D.heatField t (b q)) q.2.1) := by
      funext q
      change -(fitRead D E t (s q))+refRead D t (s q)=_
      unfold refRead s
      rw [fixed_carrier_face D (b q) (clean_carrier D q.1) q.2.1]
      rfl
    rw [heq]
    let read : D.Erased×S→D.Erased×X := fun q=>(b q,q.2.1)
    have mRead : Measurable read := hb.prodMk measurable_snd.fst
    let J : D.Erased×X→(X→L[ℝ]ℝ) := fun q=>fderiv ℝ (D.heatField t q.1) q.2
    have mJ : Measurable J := hJ
    have mL : Measurable (L : (X→L[ℝ]ℝ)→X) := L.continuous.measurable
    have mRef : Measurable (fun q : D.Erased×S=>L (J (read q))) :=
      measurable_comp_three (L : (X→L[ℝ]ℝ)→X) J read mL mJ mRead
    change Measurable (fun q : D.Erased×S=> -(fitRead D E t (s q))+L (J (read q)))
    exact (hFit.measurable.comp hs).neg.add mRef
  refine ⟨hM,V0808BorelSpatialJets.fderiv_joint (Dclean D E t) hM (fun b₀=>?_ )⟩
  exact (V0808MixedT4SignedDeltaJet.actual D ht E he (clean D b₀) (clean_carrier D b₀)).1.differentiable_one

end
end ColdStartV13.V0808MixedT4SignedJointDelta
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedJointDelta.growth
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedJointDelta.delta_borel
