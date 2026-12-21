import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitStackTriangularDet

namespace ColdStartV13.VisitStackLocalReferenceFactor
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitStackScheduledReference
open ColdStartV13.VisitShift
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S]

/-- The real logarithm already discards determinant sign. This
form uses only the genuine differentiable inverse; no orientation
assumption has to be lifted into the recursive chart book. -/
theorem row_factor_abs (p q : S→ℝ) (e : S≃ᵐS) (y : S)
    (hF : DifferentiableAt ℝ e (e.symm y)) (hI : DifferentiableAt ℝ e.symm y)
    (hp : 0<p (e.symm y)) (hq : 0<q y) :
    |(fderiv ℝ e.symm y).det| * p (e.symm y) =
      q y * Real.exp (chartLog p q e (fderiv ℝ e) (e.symm y)) := by
  let D := (fderiv ℝ e (e.symm y)).det
  have hdet : (fderiv ℝ e.symm y).det=D⁻¹ :=
    inverse_det e.toEquiv y hF hI
  have hComp := fderiv_comp y hF hI
  have hId : ((e:S→S) ∘ e.symm)=(id:S→S) := funext e.apply_symm_apply
  rw [hId,fderiv_id] at hComp
  have hd := congrArg (fun L : S→L[ℝ]S=>LinearMap.det L.toLinearMap) hComp
  change LinearMap.det (LinearMap.id : S→ₗ[ℝ]S) =
    LinearMap.det ((fderiv ℝ e (e.symm y)).toLinearMap.comp (fderiv ℝ e.symm y).toLinearMap) at hd
  rw [LinearMap.det_id,LinearMap.det_comp] at hd
  change 1=D*(fderiv ℝ e.symm y).det at hd
  have hNZ : D≠0 := by
    intro hz
    rw [hz,zero_mul] at hd
    exact one_ne_zero hd
  have hq0 : q y*D≠0 := mul_ne_zero hq.ne' hNZ
  unfold chartLog
  rw [e.apply_symm_apply,hdet,abs_inv,←Real.log_abs,Real.exp_log (abs_pos.mpr (div_ne_zero hp.ne' hq0))]
  change |D|⁻¹*p (e.symm y)=q y*|p (e.symm y)/(q y*D)|
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq]
  field_simp [hq.ne',abs_ne_zero.mpr hNZ]

variable {d : ℕ}
local notation "E" => Space d

def rootDefect (μ : Measure E) (t : ℝ) (e : E≃ᵐE) (x y : E) :=
  chartLog gaussianPDF' (fun v=>gaussianPDF' v*forceWeight μ x 1 t (Real.sqrt (1-t^2)) v)
    e (fderiv ℝ e) (e.symm y)

def pairDefect (μ : Measure E) (r g h : ℝ) (e : (E×E)≃ᵐ(E×E)) (x : E) (y : E×E) :=
  chartLog gaussianPairPDF (fun v=>gaussianPairPDF v*pairForceWeight μ x r g h v)
    e (fderiv ℝ e) (e.symm y)

/-- Original scalar root conditional reference: initialized radius
one, exact physical observed center x+t⋅y. -/
theorem root_factor (μ : Measure E) [IsProbabilityMeasure μ] {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (e : E≃ᵐE) (x y : E)
    (hF : DifferentiableAt ℝ e (e.symm y)) (hI : DifferentiableAt ℝ e.symm y) :
    (|(fderiv ℝ e.symm y).det| * gaussianPDF' (e.symm y))*heat μ 1 x =
      (heat μ (Real.sqrt (1-t^2)) (x+t • y)*gaussianPDF' y)*Real.exp (rootDefect μ t e x y) := by
  let s := Real.sqrt (1-t^2)
  have hs : 0<s := Real.sqrt_pos.mpr (by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hP := heat_pos μ (by norm_num : 0<(1:ℝ)) x
  have he : gaussianPDF' y*forceWeight μ x 1 t s y=
      gaussianPDF' y*(heat μ s (x+t • y)/heat μ 1 x) := by
    rw [scalar_conditional]
    simp only [one_mul,shiftedCenter]
  have hQ : 0<gaussianPDF' y*forceWeight μ x 1 t s y := by
    rw [he]
    exact mul_pos (gaussianPDF'_pos y) (div_pos (heat_pos μ hs _) hP)
  have hRow := row_factor_abs gaussianPDF' (fun v=>gaussianPDF' v*forceWeight μ x 1 t s v) e y
    hF hI (gaussianPDF'_pos _) hQ
  change _*_ = (heat μ s _*gaussianPDF' y)*_
  rw [hRow,he]
  change (gaussianPDF' y*(heat μ s (x+t • y)/heat μ 1 x)*Real.exp (rootDefect μ t e x y))*
    heat μ 1 x=_
  field_simp [hP.ne']

/-- Original pair conditional reference at any chart stage, with the
same local output and physical radius paid by the two signed gains. -/
theorem pair_factor (μ : Measure E) [IsProbabilityMeasure μ] {r g h : ℝ}
    (hr : 0<r) (hh : g^2+h^2<1) (e : (E×E)≃ᵐ(E×E)) (x : E) (y : E×E)
    (hF : DifferentiableAt ℝ e (e.symm y)) (hI : DifferentiableAt ℝ e.symm y) :
    (|(fderiv ℝ e.symm y).det| * gaussianPairPDF (e.symm y))*heat μ r x =
      (heat μ (r*noiseScale g h) (x+r • (g • y.1+h • y.2))*gaussianPairPDF y)*
        Real.exp (pairDefect μ r g h e x y) := by
  have hs : 0<noiseScale g h := by
    rw [local_noise_scale,radial]
    exact Real.sqrt_pos.mpr (by linarith)
  have hP := heat_pos μ hr x
  have hG (w : E×E) : 0<gaussianPairPDF w := mul_pos (gaussianPDF'_pos _) (gaussianPDF'_pos _)
  have hQ : 0<gaussianPairPDF y*pairForceWeight μ x r g h y := by
    rw [pair_conditional]
    exact mul_pos (hG _) (div_pos (heat_pos μ (mul_pos hr hs) _) hP)
  have hRow := row_factor_abs gaussianPairPDF (fun v=>gaussianPairPDF v*pairForceWeight μ x r g h v) e y
    hF hI (hG _) hQ
  rw [hRow,pair_conditional]
  change (gaussianPairPDF y*(heat μ (r*noiseScale g h) (x+r • (g • y.1+h • y.2))/heat μ r x)*
    Real.exp (pairDefect μ r g h e x y))*heat μ r x=_
  field_simp [hP.ne']
end
end ColdStartV13.VisitStackLocalReferenceFactor
#print axioms ColdStartV13.VisitStackLocalReferenceFactor.row_factor_abs
#print axioms ColdStartV13.VisitStackLocalReferenceFactor.root_factor
#print axioms ColdStartV13.VisitStackLocalReferenceFactor.pair_factor
