import ColdStartV13.VisitFreshThirdCalculus
import ColdStartV13.VisitActualRawSecond
import ColdStartV13.VisitJetPolyPrice
import ColdStartV13.VisitActualChartGainPDE
namespace ColdStartV13.VisitRawLogPrice
open Set MeasureTheory
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 650000
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedAddCommGroup (S→L[ℝ]T) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedSpace ℝ (S→L[ℝ]T) := ContinuousLinearMap.toNormedSpace
theorem ratio_jet {p : E→ℝ} (hp : RatioTwo p) : Jet (fderiv ℝ (Real.log ∘ p)) := by
  obtain ⟨C,hC,h⟩ := hp.ratio
  have hsp := hp.smooth.differentiable (by norm_num)
  have hD := hp.smooth.fderiv_right (m:=1) (by norm_num)
  have he : fderiv ℝ (Real.log ∘ p) = fun x => (p x)⁻¹ • fderiv ℝ p x := by
    funext x; exact ((hsp x).hasFDerivAt.log (hp.pos x).ne').fderiv
  have h₁ (x : E) : ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x := by
    simpa only [norm_iteratedFDeriv_one,pow_one] using h x 1 (by norm_num)
  have h₂ (x : E) : ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ C*(1+‖x‖)^2*p x := by
    simpa only [← second_norm] using h x 2 (by norm_num)
  refine ⟨(hp.smooth.log (fun x=>(hp.pos x).ne')).fderiv_right (m:=1) (by norm_num),?_,?_⟩
  · refine ⟨C,by linarith,1,fun x=>?_⟩
    change ‖‖fderiv ℝ (Real.log ∘ p) x‖‖ ≤ C*(1+‖x‖)^1
    rw [Real.norm_of_nonneg (norm_nonneg _),he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp.pos x)).le,pow_one]
    exact (mul_le_mul_of_nonneg_left (h₁ x) (inv_pos.mpr (hp.pos x)).le).trans_eq (by field_simp [(hp.pos x).ne'])
  · refine ⟨C+C^2,by positivity,2,fun x=>?_⟩
    let r := p x
    have hr : 0<r := hp.pos x
    have hi : HasFDerivAt (fun y => (p y)⁻¹) (-(r^2)⁻¹ • fderiv ℝ p x) x := by
      have h' := (hasDerivAt_inv (hp.pos x).ne').hasFDerivAt.comp x (hsp x).hasFDerivAt
      have hE : (ContinuousLinearMap.toSpanSingleton ℝ (-(r^2)⁻¹)).comp (fderiv ℝ p x) =
            -(r^2)⁻¹ • fderiv ℝ p x := by ext v; change fderiv ℝ p x v * (-(r^2)⁻¹) = -(r^2)⁻¹ * (fderiv ℝ p x v); exact mul_comm _ _
      rw [← hE]; exact h'
    have hpD := hD.differentiable_one x
    have hProd : fderiv ℝ (fun y => (p y)⁻¹ • fderiv ℝ p y) x =
      r⁻¹ • fderiv ℝ (fderiv ℝ p) x + (-(r^2)⁻¹ • fderiv ℝ p x).smulRight (fderiv ℝ p x) :=
      (hi.smul hpD.hasFDerivAt).fderiv
    change ‖‖fderiv ℝ (fderiv ℝ (Real.log ∘ p)) x‖‖ ≤ (C+C^2)*(1+‖x‖)^2
    rw [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ (Real.log ∘ p)) x)),he,hProd]
    refine (norm_add_le (r⁻¹ • fderiv ℝ (fderiv ℝ p) x) ((-(r^2)⁻¹ • fderiv ℝ p x).smulRight (fderiv ℝ p x))).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (add_le_add (ContinuousLinearMap.opNorm_smul_le r⁻¹ (fderiv ℝ (fderiv ℝ p) x))
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le (-(r^2)⁻¹) (fderiv ℝ p x)) (norm_nonneg _))).trans ?_
    rw [norm_neg,
      Real.norm_of_nonneg (inv_pos.mpr hr).le,Real.norm_of_nonneg (inv_pos.mpr (sq_pos_of_pos hr)).le]
    have hh₁ : ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*r := h₁ x
    have hh₂ : ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ C*(1+‖x‖)^2*r := h₂ x
    change r⁻¹*‖fderiv ℝ (fderiv ℝ p) x‖ + ((r^2)⁻¹*‖fderiv ℝ p x‖)*‖fderiv ℝ p x‖ ≤ _
    calc
      _ ≤ r⁻¹*(C*(1+‖x‖)^2*r)+((r^2)⁻¹*(C*(1+‖x‖)*r))*(C*(1+‖x‖)*r) := by gcongr
      _ = _ := by field_simp [hr.ne']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem density_unique (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ)
    (hp : Continuous p) (hq : Continuous q) (hP : ∀ x,0≤p x) (hQ : ∀ x,0≤q x)
    (he : densityLaw m p = densityLaw m q) : p=q := by
  have h := (withDensity_eq_iff_of_sigmaFinite hp.measurable.ennreal_ofReal.aemeasurable
    hq.measurable.ennreal_ofReal.aemeasurable).mp he
  exact Measure.eq_of_ae_eq (h.mono (fun x hx=>(ENNReal.ofReal_eq_ofReal_iff (hP x) (hQ x)).mp hx)) hp hq
end
end ColdStartV13.VisitRawLogPrice
#print axioms ColdStartV13.VisitRawLogPrice.ratio_jet
#print axioms ColdStartV13.VisitRawLogPrice.density_unique
