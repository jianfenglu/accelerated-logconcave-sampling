import ColdStartV13.VisitInitialReferenceLogPrices
import ColdStartV13.VisitFreshThirdCalculus
namespace ColdStartV13.VisitTranslatedReferenceHessian
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitAmbientGainPDE ColdStartV13.HeatEquation
open ColdStartV13.FisherHeatPointwise ColdStartV13.VisitFreshThirdCalculus
noncomputable section
set_option maxHeartbeats 900000
def center {d n : ℕ} (D : ArraySpace n d→L[ℝ]Space d) : State d n→L[ℝ]Space d :=
  ContinuousLinearMap.fst ℝ _ _ + D.comp (ContinuousLinearMap.snd ℝ _ _)
def hess {d : ℕ} (P : Measure (Space d)) (r : ℝ) (x u v : Space d) :=
  -fderiv ℝ (fderiv ℝ (logDensity P r)) x u v
/-- In the actual X-frame, the translated reference's Hessian is the
heat Hessian evaluated on the exact linear center plus the untouched
array normal curvature. No inner product is assigned to the state norm. -/
theorem native {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) (x u v : State d n) :
    -fderiv ℝ (fderiv ℝ (Real.log ∘ ref P r D)) x u v =
      hess P r (center D x) (center D u) (center D v) + ⟪u.2,v.2⟫_ℝ := by
  let C := center D
  let A := ArraySpace n d
  let p := ContinuousLinearMap.snd ℝ (Space d) A
  let f := logDensity P r
  let g := fun y : A=>Real.log (stdDensity y)
  have hf : ContDiff ℝ 2 f := logDensity_contDiff P hr 2
  have hg : ContDiff ℝ 2 g := stdDensity_contDiff.log (fun y=>(stdDensity_pos y).ne')
  have hC : ContDiff ℝ 2 (⇑C) := C.contDiff
  have hP : ContDiff ℝ 2 (⇑p) := p.contDiff
  have he : Real.log ∘ ref P r D=(f ∘ C)+(g ∘ p) := by
    funext z; exact Real.log_mul ((gaussian_density_contDiff_pos P hr).2 _).ne' (stdDensity_pos _).ne'
  have hfd : ContDiff ℝ 1 (fderiv ℝ (f ∘ C)) := (hf.comp hC).fderiv_right (m:=1) (by norm_num)
  have hgd : ContDiff ℝ 1 (fderiv ℝ (g ∘ p)) := (hg.comp hP).fderiv_right (m:=1) (by norm_num)
  have he' : fderiv ℝ (Real.log ∘ ref P r D)=fderiv ℝ (f ∘ C)+fderiv ℝ (g ∘ p) := by
    rw [he]; funext y; exact ((((hf.comp hC).differentiable (by norm_num) y).hasFDerivAt).add
      (((hg.comp hP).differentiable (by norm_num) y).hasFDerivAt)).fderiv
  have he'' := ((hfd.differentiable_one x).hasFDerivAt.add (hgd.differentiable_one x).hasFDerivAt).fderiv
  rw [he',he'',add_apply,add_apply,second_chain hf hC,second_chain hg hP]
  have hzero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : E→L[ℝ]F) (x : E) : fderiv ℝ (fderiv ℝ (⇑T)) x=0 := by
    rw [show fderiv ℝ (⇑T)=fun _=>T from funext fun _=>T.hasFDerivAt.fderiv]
    exact (hasFDerivAt_const T x).fderiv
  have hc0 := hzero C x
  have hp0 := hzero p x
  have hc1 : fderiv ℝ (⇑C) x=C := C.fderiv
  have hp1 : fderiv ℝ (⇑p) x=p := p.fderiv
  simp only [hc0,hp0,hc1,hp1]
  have hg' : fderiv ℝ g = -(innerSL ℝ : A→L[ℝ]A→L[ℝ]ℝ) := by
    funext y; ext v
    exact log_std_fderiv y v
  have hgg : fderiv ℝ (fderiv ℝ g) (p x) (p u) (p v) = -⟪u.2,v.2⟫_ℝ := by
    rw [hg']
    change fderiv ℝ (⇑(-(innerSL ℝ : A→L[ℝ]A→L[ℝ]ℝ))) (p x) (p u) (p v)=_
    rw [ContinuousLinearMap.fderiv]; rfl
  rw [hgg]; simp only [zero_apply,map_zero,add_zero]
  unfold hess; change -(fderiv ℝ (fderiv ℝ f) (C x) (C u) (C v) + -_) = _
  ring
end
end ColdStartV13.VisitTranslatedReferenceHessian
#print axioms ColdStartV13.VisitTranslatedReferenceHessian.native
