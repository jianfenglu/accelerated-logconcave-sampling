import ColdStartV13.GibbsCurvature
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Entropy change along an actual differentiable triangular transport -/
namespace ColdStartV13.EntropyJacobian

open MeasureTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def normalizedDensity (W : E → ℝ) (x : E) :=
  Real.exp (-W x)/partition W

theorem gibbs_eq_withDensity (W : E → ℝ) :
    gibbs W = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (normalizedDensity W x)) := rfl

theorem density_positive {W : E → ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E)) (x : E) :
    0 < normalizedDensity W x :=
  div_pos (Real.exp_pos _) (partition_pos hW hIW)

theorem log_normalizedDensity {W : E → ℝ} (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E)) (x : E) :
    Real.log (normalizedDensity W x) = -W x - Real.log (partition W) := by
  unfold normalizedDensity
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos hW hIW).ne',Real.log_exp]

theorem normalized_density_jacobian
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x)
    (hmap : (gibbs U).map T = gibbs V) :
    ∀ᵐ x ∂gibbs U,
      normalizedDensity U x = |(T' x).det| * normalizedDensity V (T x) := by
  have hfi : Integrable (normalizedDensity U) (volume : Measure E) :=
    hIU.div_const _
  have hgi : Integrable (normalizedDensity V) (volume : Measure E) :=
    hIV.div_const _
  have hpull : Measure.map T.symm (gibbs V) = gibbs U := by
    rw [← hmap, Measure.map_map T.symm.measurable T.measurable]
    have h : (T.symm : E → E) ∘ T = id := funext T.symm_apply_apply
    rw [h,Measure.map_id]
  have hInt : Integrable (fun x => |(T' x).det| * normalizedDensity V (T x))
      (volume : Measure E) := by
    have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (volume : Measure E) (s:=univ) MeasurableSet.univ
      (fun x _ => (hDiff x).hasFDerivWithinAt) T.injective.injOn (normalizedDensity V)
    have huniv : (T : E → E) '' univ = univ := by
      rw [Set.image_univ]
      exact Set.eq_univ_of_forall T.surjective
    rw [huniv,integrableOn_univ,integrableOn_univ] at he
    exact he.mp hgi
  have hAE : (normalizedDensity U) =ᵐ[(volume : Measure E)]
      (fun x => |(T' x).det| * normalizedDensity V (T x)) := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s hs hfin => hfi.integrableOn) (fun s hs hfin => hInt.integrableOn)
    intro s hs hfin
    have h1 := T.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul
      (volume : Measure E) hs
      (Filter.Eventually.of_forall fun x _ => (density_positive hV hIV x).le)
      hgi.integrableOn (fun x _ => (hDiff x).hasFDerivWithinAt)
    rw [← gibbs_eq_withDensity V,hpull,gibbs_eq_withDensity U,withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
        (Filter.Eventually.of_forall fun x => (density_positive hU hIU x).le)] at h1
    have h0 : 0 ≤ ∫ x in s, normalizedDensity U x ∂volume :=
      integral_nonneg fun x => (density_positive hU hIU x).le
    have h0' : 0 ≤ ∫ x in s, |(T' x).det| * normalizedDensity V (T x) ∂volume :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (density_positive hV hIV _).le
    have hr := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h0'] at hr
  have hac : gibbs U ≪ (volume : Measure E) := tilted_absolutelyContinuous _ _
  exact hac.ae_eq hAE

theorem log_normalized_densities_jacobian
    {U V : E → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x)
    (hmap : (gibbs U).map T = gibbs V) :
    ∀ᵐ x ∂gibbs U,
      Real.log |(T' x).det| =
        (-U x - Real.log (partition U)) - (-V (T x)-Real.log (partition V)) := by
  filter_upwards [normalized_density_jacobian hU hV hIU hIV T hDiff hmap] with x hx
  have h1 := density_positive hU hIU x
  have h2 := density_positive hV hIV (T x)
  have h3 : 0 < |(T' x).det| := by
    rw [hx] at h1
    exact pos_of_mul_pos_left h1 h2.le
  have h := congrArg Real.log hx
  rw [log_normalizedDensity hU hIU,Real.log_mul h3.ne' h2.ne',
    log_normalizedDensity hV hIV] at h
  linarith only [h]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def matrixOf (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem matrixOf_apply (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (i j : ι) :
    matrixOf b A i j = inner ℝ (b i) (A (b j)) := by
  rw [matrixOf,LinearMap.toMatrix_apply]
  exact b.repr_apply_apply _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem logdet_le_diagonal
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hTri : (matrixOf b A).IsLowerTriangular)
    (hpos : ∀ i, 0 < inner ℝ (b i) (A (b i))) :
    Real.log |A.det| ≤ ∑ i, (inner ℝ (b i) (A (b i))-1) := by
  change Real.log |A.toLinearMap.det| ≤ _
  rw [← LinearMap.det_toMatrix b.toBasis A.toLinearMap,
    show ((LinearMap.toMatrix b.toBasis b.toBasis) A.toLinearMap) = matrixOf b A from rfl,
    Matrix.det_of_isLowerTriangular _ hTri]
  simp_rw [matrixOf_apply]
  rw [abs_of_pos (Finset.prod_pos fun i _ => hpos i),
    Real.log_prod (fun i _ => (hpos i).ne')]
  exact Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hpos i)

end
end ColdStartV13.EntropyJacobian
