import ColdStartV13.SignedReferenceDefect
import ColdStartV13.EntropyJacobian

/-! Exact local likelihood defect of a differentiable measurable
equivalence. The transported incoming reference need not have a
pre-specified Gibbs potential. -/
namespace ColdStartV13.LocalJacobianRN
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian
open ColdStartV13.SignedReferenceDefect
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def localDefect (U V : E→ℝ) (T : E≃ᵐ E) (T' : E→E→L[ℝ] E) (x : E) : ℝ :=
  Real.log (normalizedDensity U x)-Real.log (normalizedDensity V (T x))-Real.log |(T' x).det|

set_option maxHeartbeats 1300000 in
theorem localDefect_exact {U V : E→ℝ} (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (T : E≃ᵐ E) {T' : E→E→L[ℝ] E}
    (hT : ∀ x, HasFDerivAt T (T' x) x)
    (hJ : Measurable (fun x => |(T' x).det|))
    (hJpos : ∀ x, 0 < |(T' x).det|) :
    (gibbs U).map T ≪ gibbs V ∧
    (fun x => llr ((gibbs U).map T) (gibbs V) (T x)) =ᵐ[gibbs U] localDefect U V T T' := by
  let Q := gibbs U
  let R := gibbs V
  let D := fun x => |(T' x).det| * normalizedDensity V (T x)
  let Rb := R.map T.symm
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  let : IsProbabilityMeasure R := gibbs_probability hIV
  let : IsProbabilityMeasure Rb := (Measure.isProbabilityMeasure_map_iff T.symm.measurable.aemeasurable).2 inferInstance
  have hPV : Continuous (normalizedDensity V) := hV.neg.rexp.div_const _
  have hPU : Continuous (normalizedDensity U) := hU.neg.rexp.div_const _
  have hD : Measurable D := hJ.mul (hPV.measurable.comp T.measurable)
  have hPos (x : E) : 0<D x := mul_pos (hJpos x) (density_positive hV hIV (T x))
  have hGI : Integrable (normalizedDensity V) (volume : Measure E) := hIV.div_const _
  have hDI : Integrable D (volume : Measure E) := by
    have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      (volume : Measure E) (s:=univ) MeasurableSet.univ
      (fun x _ => (hT x).hasFDerivWithinAt) T.injective.injOn (normalizedDensity V)
    have hAll : (T : E→E) '' univ = univ := Set.image_univ_of_surjective T.surjective
    rw [hAll,integrableOn_univ,integrableOn_univ] at he
    exact he.mp hGI
  have hRback : Rb = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (D x)) := by
    ext1 s hs
    have hC := T.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul
      (volume : Measure E) hs (Eventually.of_forall fun x _ => (density_positive hV hIV x).le)
      hGI.integrableOn (fun x _ => (hT x).hasFDerivWithinAt)
    rw [← gibbs_eq_withDensity V] at hC
    rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal hDI.integrableOn
      (Eventually.of_forall fun x => (hPos x).le)]
    exact hC
  have hRvol : Rb ≪ (volume : Measure E) := by
    rw [hRback]
    exact withDensity_absolutelyContinuous _ _
  have hvolR : (volume : Measure E) ≪ Rb := by
    rw [hRback]
    exact withDensity_absolutelyContinuous' hD.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hPos x)).ne')
  have hQvol : Q ≪ (volume : Measure E) := tilted_absolutelyContinuous _ _
  have hQR : Q ≪ Rb := hQvol.trans hvolR
  have he : Rb.map T = R := by
    rw [Measure.map_map T.measurable T.symm.measurable]
    rw [show (T : E→E) ∘ T.symm = id from funext T.apply_symm_apply,Measure.map_id]
  have hQLog : llr Q volume =ᵐ[Q] (fun x => Real.log (normalizedDensity U x)) := by
    have hRN := (volume : Measure E).rnDeriv_withDensity hPU.measurable.ennreal_ofReal
    rw [← gibbs_eq_withDensity U] at hRN
    filter_upwards [hQvol.ae_eq hRN] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (density_positive hU hIU x).le]
  have hRbLog : llr Rb volume =ᵐ[Q] (fun x => Real.log (D x)) := by
    have hRN := (volume : Measure E).rnDeriv_withDensity hD.ennreal_ofReal
    rw [← hRback] at hRN
    filter_upwards [hQvol.ae_eq hRN] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (hPos x).le]
  have hQImg : Q.map T ≪ R := by
    rw [← he]
    exact hQR.map T.measurable
  refine ⟨hQImg,?_⟩
  have hPush := llr_push_ae Q Rb T hQR
  rw [he] at hPush
  refine hPush.trans ?_
  filter_upwards [llr_ref_trans Q Rb volume hQR hRvol,hQLog,hRbLog] with x hAdd h1 h2
  have h2' : Real.log (D x) = Real.log |(T' x).det|+Real.log (normalizedDensity V (T x)) := by
    unfold D
    exact Real.log_mul (hJpos x).ne' (density_positive hV hIV (T x)).ne'
  unfold localDefect
  change llr Q volume x = llr Q Rb x+llr Rb volume x at hAdd
  rw [h1,h2,h2'] at hAdd
  linarith only [hAdd]

end
end ColdStartV13.LocalJacobianRN

