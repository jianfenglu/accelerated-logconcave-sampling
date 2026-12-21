import ColdStartV13.VisitFreshPullback
import ColdStartV13.VisitStackNativeFibreChart

namespace ColdStartV13.VisitStackConditionalReference
open MeasureTheory ProbabilityTheory Finset Real ContinuousLinearMap
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianPosterior
open private pos_normalizer from ColdStartV13.GaussianObservation
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def heat (μ : Measure E) (r : ℝ) (x : E) := prefactor E r*normalizer μ r x

omit [FiniteDimensional ℝ E] in
theorem heat_pos (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (x : E) :
    0<heat μ r x := by
  have hn := pos_normalizer μ r x
  unfold heat prefactor
  positivity

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem scalar_conditional (μ : Measure E) (x z : E) (r g s : ℝ) :
    gaussianPDF' z*forceWeight μ x r g s z =
      gaussianPDF' z*(heat μ (r*s) (shiftedCenter x r g z)/heat μ r x) := rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pair_conditional (μ : Measure E) (x : E) (z : E×E) (r g h : ℝ) :
    gaussianPairPDF z*pairForceWeight μ x r g h z =
      gaussianPairPDF z*(heat μ (r*noiseScale g h) (x+r • (g • z.1+h • z.2))/heat μ r x) := by
  unfold pairForceWeight forceWeight heat
  rw [backProjection_center]

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

omit [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] in
/-- Reciprocal determinants in the actual inverse, detached from
the ambient norm and any dimension factors. -/
theorem inverse_det (e : S≃S) (z : S)
    (hF : DifferentiableAt ℝ e (e.symm z)) (hI : DifferentiableAt ℝ e.symm z) :
    (fderiv ℝ e.symm z).det=((fderiv ℝ e (e.symm z)).det)⁻¹ := by
  have hId : e ∘ e.symm = (id : S→S) := funext e.apply_symm_apply
  have h := fderiv_comp z hF hI
  rw [hId,fderiv_id] at h
  have hDet := congrArg (fun L : S→L[ℝ]S=>LinearMap.det L.toLinearMap) h
  change LinearMap.det (LinearMap.id : S→ₗ[ℝ]S) =
    LinearMap.det ((fderiv ℝ e (e.symm z)).toLinearMap.comp (fderiv ℝ e.symm z).toLinearMap) at hDet
  rw [LinearMap.det_id,LinearMap.det_comp] at hDet
  exact (inv_eq_of_mul_eq_one_right hDet.symm).symm

omit [FiniteDimensional ℝ S] [BorelSpace S] in
/-- The actual fixed-center row defect gives the exponential density
ratio appearing in the stacked reference-product identity. -/
theorem row_factor (p q : S→ℝ) (Θ : S≃ᵐS) (z : S)
    (hF : DifferentiableAt ℝ Θ z) (hI : DifferentiableAt ℝ Θ.symm (Θ z))
    (hp : 0<p z) (hq : 0<q (Θ z)) (hD : 0<(fderiv ℝ Θ z).det) :
    |(fderiv ℝ Θ.symm (Θ z)).det| * p z =
      q (Θ z)*exp (chartLog p q Θ (fderiv ℝ Θ) z) := by
  have h := inverse_det Θ.toEquiv (Θ z)
  have he := Θ.symm_apply_apply z
  have hF' : DifferentiableAt ℝ Θ.toEquiv (Θ.symm (Θ z)) := he.symm ▸ hF
  have hd₀ : (fderiv ℝ Θ.symm (Θ z)).det=((fderiv ℝ Θ (Θ.symm (Θ z))).det)⁻¹ :=
    h hF' hI
  have hd : (fderiv ℝ Θ.symm (Θ z)).det=((fderiv ℝ Θ z).det)⁻¹ :=
    hd₀.trans (congrArg (fun y : S=>((fderiv ℝ Θ y).det)⁻¹) he)
  exact calc
    _ = ((fderiv ℝ Θ z).det)⁻¹*p z := by
      rw [hd,abs_of_pos (inv_pos.mpr hD)]
    _ = _ := by
      rw [chartLog,exp_log (div_pos hp (mul_pos hq hD))]
      field_simp [hD.ne',hq.ne']

/-- Positive conditional Gaussian observation PDFs telescope along
the exact sequence of updated center and remaining radius, including
both scalar and pair legs in the same stack. -/
theorem heat_telescope (N : ℕ) (H Γ : ℕ→ℝ) (hH : ∀i,0<H i) :
    H 0*(∏i ∈ range N, Γ i*(H (i+1)/H i))=H N*∏i ∈ range N,Γ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ,prod_range_succ,←mul_assoc,ih]
    field_simp [(hH N).ne']

/-- Nonnegative block determinants and genuine local observed
reference factors assemble in the correct order on the same tape. -/
theorem full_factor (N : ℕ) (H γraw γout invdet j : ℕ→ℝ) (hH : ∀i,0<H i)
    (hrow : ∀i<N,invdet i*γraw i=(γout i*(H (i+1)/H i))*exp (j i)) :
    (∏i ∈ range N,invdet i)*(H 0*∏i ∈ range N,γraw i) =
      (H N*∏i ∈ range N,γout i)*(∏i ∈ range N,exp (j i)) := by
  calc
    _ = H 0*∏i ∈ range N,invdet i*γraw i := by rw [prod_mul_distrib]; ring
    _ = H 0*∏i ∈ range N,(γout i*(H (i+1)/H i))*exp (j i) := by
      congr 1
      exact prod_congr rfl (fun i hi=>hrow i (mem_range.mp hi))
    _ = _ := by rw [prod_mul_distrib,←mul_assoc,heat_telescope N H γout hH]
end
end ColdStartV13.VisitStackConditionalReference
#print axioms ColdStartV13.VisitStackConditionalReference.scalar_conditional
#print axioms ColdStartV13.VisitStackConditionalReference.pair_conditional
#print axioms ColdStartV13.VisitStackConditionalReference.inverse_det
#print axioms ColdStartV13.VisitStackConditionalReference.row_factor
#print axioms ColdStartV13.VisitStackConditionalReference.full_factor
