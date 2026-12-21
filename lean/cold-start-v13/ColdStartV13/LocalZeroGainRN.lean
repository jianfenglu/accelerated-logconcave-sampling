import ColdStartV13.LocalZeroGainCoordinates
import ColdStartV13.EntropyJacobian
import ColdStartV13.ExactLMCMixing
import ColdStartV13.SignedReferenceDefect
import Mathlib.Topology.Order.IntermediateValue

/-! At zero gain the original conditional reference is exactly γ⊗γ.
A product Haar change of variables gives the real source Eq.(lag)
likelihood defect on the actual two-vector block. -/
namespace ColdStartV13.LocalZeroGainRN
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open ColdStartV13.EntropyJacobian ColdStartV13.ExactLMCMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalZeroGainCoordinates ColdStartV13.SignedReferenceDefect
open scoped NNReal ENNReal ContDiff

noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem det_positive (D : B→L[ℝ] B) (hD : ‖D‖<1) :
    0<(1-D).det := by
  let g : ℝ→ℝ := fun t => (1-t • D).det
  have hg : Continuous g := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : g 0 = 1 := by
    unfold g
    rw [zero_smul,sub_zero]
    exact LinearMap.det_id
  have h1 : g 1 = (1-D).det := by simp [g]
  have hNonzero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t ≠ 0 := by
    have hB : ‖t • D‖<1 := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg D) ht.2).trans_lt hD
    let e : B ≃L[ℝ] B := ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hB).unit
    have he : (e : B→L[ℝ] B)=1-t • D := (isUnit_one_sub_of_norm_lt_one hB).unit_spec
    unfold g
    rw [← he]
    exact e.toLinearEquiv.isUnit_det'.ne_zero
  by_contra! h
  have hz : (0:ℝ) ∈ Icc (g 1) (g 0) := ⟨h1.symm ▸ h, h0.symm ▸ zero_le_one⟩
  obtain ⟨t,ht,hEq⟩ := (intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hg.continuousOn) hz
  exact hNonzero t ht hEq

variable [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

set_option maxHeartbeats 800000 in
omit [CompleteSpace B] in
/-- A positive ordinary Haar density, with the same law on both
sides of the transformation, as in a local zero-gain block. -/
theorem exact_sameReference_RN (μ : Measure B) [IsAddHaarMeasure μ]
    {g : B→ℝ} (hg : Measurable g) (hgI : Integrable g μ) (hgP : ∀ y, 0<g y)
    (T : B≃ᵐ B) {T' : B→B→L[ℝ] B}
    (hT : ∀ y, HasFDerivAt T (T' y) y)
    (hJ : Measurable (fun y => (T' y).det)) (hJP : ∀ y, 0<(T' y).det)
    (Q : Measure B) [IsProbabilityMeasure Q]
    (hQ : Q = μ.withDensity (fun y => ENNReal.ofReal (g y))) :
    Q.map T ≪ Q ∧
      (fun y => llr (Q.map T) Q (T y)) =ᵐ[Q]
        fun y => Real.log (g y)-Real.log (g (T y))-Real.log (T' y).det := by
  let Rb := Q.map T.symm
  let D := fun y => (T' y).det * g (T y)
  have hD : Measurable D := hJ.mul (hg.comp T.measurable)
  have hDP (y : B) : 0<D y := mul_pos (hJP y) (hgP _)
  have hDI : Integrable D μ := by
    have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
      (s:=univ) MeasurableSet.univ (fun y _ => (hT y).hasFDerivWithinAt) T.injective.injOn g
    rw [Set.image_univ_of_surjective T.surjective,integrableOn_univ,integrableOn_univ] at he
    have hp := he.mp hgI
    simp_rw [smul_eq_mul, abs_of_pos (hJP _)] at hp
    exact hp
  have hRb : Rb = μ.withDensity (fun y => ENNReal.ofReal (D y)) := by
    ext1 s hs
    have hC := T.withDensity_ofReal_map_symm_apply_eq_integral_abs_det_fderiv_mul μ hs
      (Eventually.of_forall fun y _ => (hgP y).le)
      hgI.integrableOn (fun y _ => (hT y).hasFDerivWithinAt)
    simp_rw [abs_of_pos (hJP _)] at hC
    rw [withDensity_apply _ hs,← ofReal_integral_eq_lintegral_ofReal hDI.integrableOn
      (Eventually.of_forall fun y => (hDP y).le)]
    rw [← hQ] at hC
    exact hC
  have hQvol : Q ≪ μ := hQ ▸ withDensity_absolutelyContinuous _ _
  have hRvol : Rb ≪ μ := hRb ▸ withDensity_absolutelyContinuous _ _
  have hvolR : μ ≪ Rb := by
    rw [hRb]
    exact withDensity_absolutelyContinuous' hD.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hDP y)).ne')
  have hQR := hQvol.trans hvolR
  have hmap : Rb.map T = Q := by
    rw [Measure.map_map T.measurable T.symm.measurable]
    rw [show (T : B→B) ∘ T.symm = id from funext T.apply_symm_apply,Measure.map_id]
  have hQLog : llr Q μ =ᵐ[Q] (fun y => Real.log (g y)) := by
    have hn := μ.rnDeriv_withDensity hg.ennreal_ofReal
    rw [← hQ] at hn
    filter_upwards [hQvol.ae_eq hn] with y hy
    rw [llr,hy,ENNReal.toReal_ofReal (hgP y).le]
  have hRbLog : llr Rb μ =ᵐ[Q] (fun y => Real.log (D y)) := by
    have hn := μ.rnDeriv_withDensity hD.ennreal_ofReal
    rw [← hRb] at hn
    filter_upwards [hQvol.ae_eq hn] with y hy
    rw [llr,hy,ENNReal.toReal_ofReal (hDP y).le]
  refine ⟨hmap ▸ hQR.map T.measurable,?_⟩
  have hPush := llr_push_ae Q Rb T hQR
  rw [hmap] at hPush
  refine hPush.trans ?_
  filter_upwards [llr_ref_trans Q Rb μ hQR hRvol,hQLog,hRbLog] with y hAdd h1 h2
  change llr Q μ y = llr Q Rb y+llr Rb μ y at hAdd
  rw [h1,h2,show Real.log (D y) = Real.log (T' y).det + Real.log (g (T y)) from
    Real.log_mul (hJP y).ne' (hgP _).ne'] at hAdd
  linarith only [hAdd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : ℕ} {q L r : ℝ}

def reference (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E×E) :=
  (stdGaussian E).prod (stdGaussian E)

def referenceDensity (z : E×E) : ℝ :=
  normalizedDensity (quadratic (E:=E) 1) z.1 * normalizedDensity (quadratic (E:=E) 1) z.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fibreDerivative (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 1 (F.force t)) (x : E) (z : E×E) :
    let B := fun z : E×E => phi0 F hr hr1 u (x,z)
    ContDiff ℝ 1 B ∧ 0<(fderiv ℝ B z).det := by
  intro B
  let C := fun z : E×E => correction F hr hr1 u (x,z)
  have hC : ContDiff ℝ 1 C := (correction_contDiff F hr hr1 u hF one_ne_zero).comp
    (contDiff_const.prodMk contDiff_id)
  have hL : LipschitzWith k C := by
    change LipschitzWith k (correction F hr hr1 u ∘ fun z : E×E => (x,z))
    simpa using hLip.comp ((LipschitzWith.const x).prodMk LipschitzWith.id)
  have hdc := (hC.differentiable one_ne_zero z).hasFDerivAt
  have hN := (hdc.le_of_lipschitz hL).trans_lt
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have hd : HasFDerivAt B (1-fderiv ℝ C z) z := (hasFDerivAt_id z).sub hdc
  exact ⟨contDiff_id.sub hC,hd.fderiv.symm ▸ det_positive _ hN⟩

set_option maxHeartbeats 1000000 in
theorem phi0_source_RN (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 1 (F.force t)) (x : E) :
    let Q := reference E
    let B := fun z : E×E => phi0 F hr hr1 u (x,z)
    Q.map B ≪ Q ∧ (fun z => llr (Q.map B) Q (B z)) =ᵐ[Q]
      fun z => Real.log (referenceDensity z)-Real.log (referenceDensity (B z))-
        Real.log (fderiv ℝ B z).det := by
  intro Q B
  let T := (fibreHomeomorph F hr hr1 u hLip hk x).toMeasurableEquiv
  have he : (T : (E×E)→(E×E)) = B := funext (fibreHomeomorph_apply F hr hr1 u hLip hk x)
  have hB : ContDiff ℝ 1 B := (fibreDerivative F hr hr1 u hLip hk hF x 0).1
  have hT (z : E×E) : HasFDerivAt T (fderiv ℝ B z) z := by
    rw [he]
    exact ((hB.differentiable one_ne_zero) z).hasFDerivAt
  have hJ : Measurable (fun z => (fderiv ℝ B z).det) :=
    (ContinuousLinearMap.continuous_det.comp (hB.continuous_fderiv (by norm_num))).measurable
  have hJP (z : E×E) : 0<(fderiv ℝ B z).det := (fibreDerivative F hr hr1 u hLip hk hF x z).2
  let U := quadratic (E:=E) 1
  let g := normalizedDensity U
  have hU : Continuous U := by unfold U quadratic; fun_prop
  have hUI := quadratic_integrable (E:=E) one_pos
  have hgC : Continuous g := hU.neg.rexp.div_const _
  have hgI : Integrable g volume := hUI.div_const _
  have hgP (z : E) : 0<g z := density_positive hU hUI z
  have hq : stdGaussian E = (volume : Measure E).withDensity (fun z => ENNReal.ofReal (g z)) :=
    (gaussian_eq_gibbs_quadratic (E:=E)).trans (gibbs_eq_withDensity U)
  let μ := (volume : Measure E).prod (volume : Measure E)
  have hQ : Q = μ.withDensity (fun z => ENNReal.ofReal (referenceDensity z)) := by
    change (stdGaussian E).prod (stdGaussian E) = _
    rw [hq,prod_withDensity hgC.measurable.ennreal_ofReal hgC.measurable.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hgP z.1).le).symm
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((stdGaussian E).prod (stdGaussian E)))
  let : IsAddHaarMeasure μ := inferInstanceAs (IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E)))
  have hR := exact_sameReference_RN μ ((hgC.comp continuous_fst).mul (hgC.comp continuous_snd)).measurable
    (hgI.mul_prod hgI) (fun z => mul_pos (hgP z.1) (hgP z.2)) T hT hJ hJP Q hQ
  simpa only [he,Pi.mul_apply,Function.comp_apply,g,U,referenceDensity] using hR

end
end ColdStartV13.LocalZeroGainRN
