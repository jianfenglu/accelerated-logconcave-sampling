import ColdStartV13.EntropyJacobian
import ColdStartV13.ClockJacobi
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Genuine change of variables and log score for a positively oriented,
invertible comparison chart. The density is defined using the inverse
rather than hypothesized to describe the transported law. This does not
supply global smooth invertibility or estimates for a numerical row stack. -/
namespace ColdStartV13.VisitComparisonPushScore
open MeasureTheory Filter Set ColdStartV13.ClockJacobi
open scoped ENNReal ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def pushedDensity (T : E ≃ᵐ E) (a : E→ℝ) (y : E) : ℝ :=
  |(fderiv ℝ T.symm y).det| * a (T.symm y)

def pushedLog (T : E ≃ᵐ E) (a : E→ℝ) (y : E) : ℝ :=
  Real.log (pushedDensity T a y)

/-- Exact density of the true pushforward. There is no invoked output
measure identity or externally supplied RN version. -/
theorem map_withDensity_eq_pushedDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ᵐ E) (hTi : Differentiable ℝ T.symm) {a : E→ℝ}
    (ha : ∀ x, 0 ≤ a x) (haI : Integrable a μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (a x))).map T =
      μ.withDensity (fun y => ENNReal.ofReal (pushedDensity T a y)) := by
  have hAll : (T.symm : E→E) '' univ = univ := Set.image_univ_of_surjective T.symm.surjective
  have hI : Integrable (pushedDensity T a) μ := by
    have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
      (s:=univ) MeasurableSet.univ
      (fun x _ => (hTi x).hasFDerivAt.hasFDerivWithinAt) T.symm.injective.injOn a
    rw [hAll,integrableOn_univ,integrableOn_univ] at h
    exact h.mp haI
  ext1 s hs
  have h := T.symm.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul
    μ hs (Eventually.of_forall fun x _ => ha x) haI.integrableOn
    (fun x _ => (hTi x).hasFDerivAt.hasFDerivWithinAt)
  rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal hI.integrableOn
    (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (ha _))]
  exact h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem invDeriv_comp_forward (T : E ≃ᵐ E) {x : E}
    (hT : DifferentiableAt ℝ T x) (hTi : DifferentiableAt ℝ T.symm (T x)) :
    (fderiv ℝ T.symm (T x)).comp (fderiv ℝ T x) = 1 := by
  have h := (hTi.hasFDerivAt.comp x hT.hasFDerivAt)
  have he : (T.symm : E→E) ∘ T = id := funext T.symm_apply_apply
  rw [he] at h
  exact h.unique (hasFDerivAt_id x)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem invDeriv_det (T : E ≃ᵐ E) {x : E}
    (hT : DifferentiableAt ℝ T x) (hTi : DifferentiableAt ℝ T.symm (T x))
    (hPos : 0 < (fderiv ℝ T x).det) :
    (fderiv ℝ T.symm (T x)).det = ((fderiv ℝ T x).det)⁻¹ := by
  have h := congrArg ContinuousLinearMap.det (invDeriv_comp_forward T hT hTi)
  change LinearMap.det ((fderiv ℝ T.symm (T x)).comp (fderiv ℝ T x)).toLinearMap =
    LinearMap.det (LinearMap.id : E→ₗ[ℝ] E) at h
  change LinearMap.det ((fderiv ℝ T.symm (T x)).toLinearMap.comp
    (fderiv ℝ T x).toLinearMap) = LinearMap.det (LinearMap.id : E→ₗ[ℝ] E) at h
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  exact (mul_eq_one_iff_eq_inv₀ hPos.ne').mp h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Pointwise normalized log-density change. The input can be the actual
post-refresh density; the sign in the log-Jacobian correction is negative. -/
theorem pushedLog_comp (T : E ≃ᵐ E) {a : E→ℝ} (ha : ∀ x, 0<a x)
    (hT : Differentiable ℝ T) (hTi : Differentiable ℝ T.symm)
    (hPos : ∀ x, 0 < (fderiv ℝ T x).det) :
    pushedLog T a ∘ T = fun x => Real.log (a x)-Real.log ((fderiv ℝ T x).det) := by
  funext x
  change Real.log (|(fderiv ℝ T.symm (T x)).det| * a (T.symm (T x))) = _
  rw [T.symm_apply_apply,invDeriv_det T (hT x) (hTi (T x)) (hPos x),
    abs_of_pos (inv_pos.mpr (hPos x)),Real.log_mul (inv_pos.mpr (hPos x)).ne' (ha x).ne',
    Real.log_inv]
  ring

set_option maxHeartbeats 600000 in
omit [BorelSpace E] in
/-- Tested absolute comparison score in an *output* direction, using
the exact inverse tangent and the forward determinant trace. The last
term is not absorbed in a free score premise. -/
theorem pushedLog_fderiv_apply (T : E ≃ᵐ E) {a : E→ℝ} (ha : ∀ x, 0<a x)
    (hT : ContDiff ℝ 2 T) (hTi : Differentiable ℝ T.symm)
    (hPos : ∀ x, 0 < (fderiv ℝ T x).det)
    {x : E} (haD : DifferentiableAt ℝ a x) (U : E ≃L[ℝ] E)
    (hU : fderiv ℝ T x = (U : E→L[ℝ] E)) (v : E) :
    fderiv ℝ (pushedLog T a) (T x) v =
      fderiv ℝ (fun y => Real.log (a y)) x (U.symm v) -
      LinearMap.trace ℝ E (((U.symm : E→L[ℝ] E).comp
        (fderiv ℝ (fderiv ℝ T) x (U.symm v))).toLinearMap) := by
  have hL := pushedLog_comp T ha (hT.differentiable (by norm_num)) hTi hPos
  have he : pushedLog T a = (fun y => Real.log (a y)-Real.log ((fderiv ℝ T y).det)) ∘ T.symm := by
    funext y
    have hh := congrFun hL (T.symm y)
    simpa only [Function.comp_apply,T.apply_symm_apply] using hh
  have hdT : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (hT.contDiffAt.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (fun y => Real.log (a y)) x :=
    (Real.differentiableAt_log (ha x).ne').comp x haD
  have hJ : DifferentiableAt ℝ (fun y => Real.log ((fderiv ℝ T y).det)) x := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : E→L[ℝ] E => A.det) ∘ fderiv ℝ T) x
    exact (Real.differentiableAt_log (hPos x).ne').comp x ((det_differentiable _).comp x hdT)
  have hi := invDeriv_comp_forward T ((hT.differentiable (by norm_num)) x) (hTi (T x))
  have hinv (w : E) : fderiv ℝ T.symm (T x) w = U.symm w := by
    have hh := congrArg (fun A : E→L[ℝ] E => A (U.symm w)) hi
    change fderiv ℝ T.symm (T x) (fderiv ℝ T x (U.symm w)) = U.symm w at hh
    rw [hU,ContinuousLinearEquiv.coe_coe,U.apply_symm_apply] at hh
    exact hh
  have hSub : DifferentiableAt ℝ (fun y => Real.log (a y)-Real.log ((fderiv ℝ T y).det))
      (T.symm (T x)) := by
    change DifferentiableAt ℝ ((fun y => Real.log (a y)) - (fun y => Real.log ((fderiv ℝ T y).det)))
      (T.symm (T x))
    rw [T.symm_apply_apply]
    exact hd.sub hJ
  rw [he,fderiv_comp (T x) hSub (hTi (T x)),
    ContinuousLinearMap.comp_apply,hinv,T.symm_apply_apply]
  change (fderiv ℝ ((fun y => Real.log (a y)) - (fun y => Real.log ((fderiv ℝ T y).det))) x)
    (U.symm v) = _
  rw [fderiv_sub hd hJ,sub_apply,
    logDet_fderiv_apply hdT.hasFDerivAt U hU (hPos x)]

section PositionRead
variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The literal read \(Y=X+\mathbf d^\top A'\) of the paper.
The array slot can include the spare (with zero read coefficient). -/
def comparisonPositionRead (D : R→L[ℝ] X) : (X×R)→L[ℝ] (X×R) :=
  ((ContinuousLinearMap.fst ℝ X R)+(D.comp (ContinuousLinearMap.snd ℝ X R))).prod
    (ContinuousLinearMap.snd ℝ X R)

theorem comparisonPositionRead_apply (D : R→L[ℝ] X) (x : X) (a : R) :
    comparisonPositionRead D (x,a) = (x+D a,a) := rfl

/-- Exact covector pullback in the real comparison chart. Holding
the array fixed leaves the position score unchanged. Varying any
array row adds its coefficient times that same position score. -/
theorem comparison_read_score_direction (D : R→L[ℝ] X) {l : X×R→ℝ}
    {x : X} {a : R} (hl : DifferentiableAt ℝ l (x+D a,a)) (v : X) (w : R) :
    fderiv ℝ (l ∘ comparisonPositionRead D) (x,a) (v,w) =
      fderiv ℝ l (x+D a,a) (v+D w,w) := by
  rw [fderiv_comp (x,a) hl (comparisonPositionRead D).differentiableAt,
    (comparisonPositionRead D).fderiv,ContinuousLinearMap.comp_apply,
    comparisonPositionRead_apply,comparisonPositionRead_apply]

theorem comparison_read_fixed_array_score (D : R→L[ℝ] X) {l : X×R→ℝ}
    {x : X} {a : R} (hl : DifferentiableAt ℝ l (x+D a,a)) (v : X) :
    fderiv ℝ (l ∘ comparisonPositionRead D) (x,a) (v,0) =
      fderiv ℝ l (x+D a,a) (v,0) := by
  simpa only [map_zero,add_zero] using comparison_read_score_direction D hl v 0

end PositionRead

end
end ColdStartV13.VisitComparisonPushScore

open ColdStartV13.VisitComparisonPushScore
#print axioms map_withDensity_eq_pushedDensity
#print axioms pushedLog_comp
#print axioms pushedLog_fderiv_apply
#print axioms comparison_read_score_direction
#print axioms comparison_read_fixed_array_score
