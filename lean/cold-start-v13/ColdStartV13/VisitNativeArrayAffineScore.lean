import ColdStartV13.VisitAngularZeroSpare
import ColdStartV13.VisitProjectedAffinePrice
namespace ColdStartV13.VisitNativeArrayAffineScore
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativeArrayBilinear ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitActualAngularMixed
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence ColdStartV13.VisitAmbientGainPDE
open ColdStartV13.VisitTranslatedReferenceHessian ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeTranslatedReference ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSpareTranslation ColdStartV13.FisherHeatPointwise
noncomputable section
set_option maxHeartbeats 1100000
def pull {d n : ℕ} (C : State d n≃State d n) (x : State d n) :=
  arrayJac C.symm x
def logJac {d n : ℕ} (C : State d n≃State d n) (x : State d n) :=
  Real.log |(fderiv ℝ C.symm x).det|
theorem raw_array {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hp : ∀x,0<k x)
    (c : Fin n→ℝ) (x : State d n) :
    G (Real.log ∘ raw k c) x=lift c (momentum k c x)-x.2 := by
  apply ext_inner_right ℝ
  intro w
  rw [array_covector,input_spatial k hk hp c x.1 x.2 w,inner_sub_left]
  let g := fun y=>mid k (x.1,y)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hg : ContDiff ℝ 2 g := ((hk.log (fun y=>(hp y).ne')).comp T.contDiff).comp (contDiff_const.prodMk contDiff_id)
  have hd := ((hg.differentiable (by norm_num) ((lift c).adjoint x.2)).hasFDerivAt.comp x.2 (lift c).adjoint.hasFDerivAt).fderiv
  change fderiv ℝ (g ∘ (lift c).adjoint) x.2 w-_=_
  rw [hd,ContinuousLinearMap.comp_apply,← inner_gradient_left,← (lift c).adjoint_inner_right]
  rfl
theorem ref_array {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0<r) (D : ArraySpace n d→L[ℝ]Space d) (x : State d n) :
    G (Real.log ∘ ref P r D) x=D.adjoint (gradient (logDensity P r) (center D x))-x.2 := by
  apply ext_inner_right ℝ
  intro w
  let C := center D
  let p := ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)
  let f := logDensity P r
  let g := fun y : ArraySpace n d=>Real.log (VisitComplementDensity.stdDensity y)
  have hf := ((logDensity_contDiff P hr 2).differentiable (by norm_num) (C x)).hasFDerivAt.comp x C.hasFDerivAt
  have hg := (((VisitComplementDensity.stdDensity_contDiff (E:=ArraySpace n d)).log
    (fun z=>(VisitComplementDensity.stdDensity_pos z).ne')).differentiable (by norm_num) (p x)).hasFDerivAt.comp x p.hasFDerivAt
  have he : Real.log ∘ ref P r D=(f ∘ C)+(g ∘ p) := by
    funext y
    exact Real.log_mul ((HeatEquation.gaussian_density_contDiff_pos P hr).2 _).ne'
      (VisitComplementDensity.stdDensity_pos _).ne'
  rw [array_covector,he,(hf.add hg).fderiv,inner_sub_left]
  change (fderiv ℝ f (C x)) (0+D w)+fderiv ℝ g x.2 w=_
  rw [zero_add,show g=(fun z=>Real.log (VisitComplementDensity.stdDensity z)) from rfl,log_std_fderiv,
    ←inner_gradient_left,←D.adjoint_inner_left,sub_eq_add_neg]
theorem inv_fixed {d n : ℕ} (C : State d n≃State d n) (hC : ∀x,(C x).1=x.1) :
    ∀x,(C.symm x).1=x.1 := by
  intro x; exact (hC (C.symm x)).symm.trans (congrArg Prod.fst (C.apply_symm_apply x))
theorem inv_spatial {d n : ℕ} (C : State d n≃State d n) (hC : ∀x,(C x).1=x.1) (hi : Differentiable ℝ C.symm)
    (x : State d n) (w : ArraySpace n d) :
    fderiv ℝ C.symm x (0,w)=(0,pull C x w) := by
  let P := ContinuousLinearMap.fst ℝ (Space d) (ArraySpace n d)
  have h := (P.hasFDerivAt.comp x (hi x).hasFDerivAt).fderiv
  rw [show ⇑P ∘ ⇑C.symm = ⇑P from funext (inv_fixed C hC),P.fderiv] at h
  exact Prod.ext (congrArg (fun T : State d n→L[ℝ]Space d=>T (0,w)) h.symm) rfl
def offset {d n : ℕ} (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d) (C : State d n≃State d n)
    (x : State d n) :=
  G (logJac C) x - (pull C x).adjoint (C.symm x).2 - G (Real.log ∘ ref P r D) x
/-- The exact same array residual used in both mixed terms is affine in
the true momentum score, with the transposed inverse array derivative
as coefficient. No precision-dependent Jacobian is introduced. -/
theorem residual {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (c : Fin n→ℝ) (C : State d n≃State d n) (hC : ContDiff ℝ 3 C) (hi : ContDiff ℝ 3 C.symm)
    (hX : ∀x,(C x).1=x.1) (x : State d n) :
    let L := fun y=>Real.log (obs C (raw k c) y/ref P r D y)
    G L x-lift c (Z k c C x) =
      (((pull C x).adjoint.comp (lift c)-lift c) : Space d→L[ℝ]ArraySpace n d) (Z k c C x)+offset P r D C x := by
  intro L
  let p := raw k c
  let q := ref P r D
  let ρ := Real.log ∘ p
  have hp := raw_jets k hk hpos c
  have hp' : Differentiable ℝ ρ := (hp.1.log (fun x=>(hp.2 x).ne')).differentiable (by norm_num)
  have hq := reference_density P hr D
  have hq' := (hq.2.1.log (fun x=>(hq.2.2 x).ne')).differentiable (by norm_num)
  have hJ : Differentiable ℝ (logJac C) :=
    logdet_diff (hi.of_le (by norm_num)) (hC.differentiable (by norm_num))
  have hi' := hi.differentiable (by norm_num)
  have he : L=(logJac C+ρ ∘ C.symm)-(Real.log ∘ q) := by
    funext y
    have hn := (det_inverse (C:=C.symm) hi' (hC.differentiable (by norm_num)) y).1
    exact (Real.log_div ((mul_pos (abs_pos.mpr hn) (hp.2 _)).ne') (hq.2.2 y).ne').trans (by
      change Real.log (|(fderiv ℝ C.symm y).det| * p (C.symm y))-Real.log (q y)=_
      rw [Real.log_mul (abs_ne_zero.mpr hn) (hp.2 _).ne']; rfl)
  have h : fderiv ℝ (logJac C+ρ ∘ C.symm-Real.log ∘ q) x = _ := (((hJ x).hasFDerivAt.add ((hp' (C.symm x)).hasFDerivAt.comp x (hi' x).hasFDerivAt)).sub
    (hq' x).hasFDerivAt).fderiv
  have hG : G L x=G (logJac C) x+(pull C x).adjoint (G ρ (C.symm x))-G (Real.log ∘ q) x := by
    apply ext_inner_right ℝ
    intro w
    rw [array_covector,he,h,inner_sub_left,inner_add_left,array_covector,array_covector,
      (pull C x).adjoint_inner_left,array_covector]
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,inv_spatial C hX hi' x w]
    rfl
  rw [hG,raw_array k hk hpos]
  change _=(((pull C x).adjoint.comp (lift c)-lift c) : Space d→L[ℝ]ArraySpace n d) (Z k c C x)+offset P r D C x
  unfold offset Z
  simp only [map_sub,sub_apply,ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_apply,q]
  abel
end
end ColdStartV13.VisitNativeArrayAffineScore
#print axioms ColdStartV13.VisitNativeArrayAffineScore.residual
