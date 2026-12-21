import ColdStartV13.VisitTimeHeatScorePrice
import ColdStartV13.VisitDensitySecondRatio
import ColdStartV13.VisitRawLogPrice
namespace ColdStartV13.VisitWindowLogJet
open Set MeasureTheory
open ColdStartV13.VisitTimeHeatScorePrice ColdStartV13.VisitDensitySecondRatio
open ColdStartV13.RelativeDeBruijn ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 650000
theorem point {p : E→ℝ} (hs : ContDiff ℝ 2 p) (pos : ∀x,0<p x) {C : ℝ} (hC : 0<C) (x : E)
    (h₁ : ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x)
    (h₂ : ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ C*(1+‖x‖)^2*p x) :
    ‖fderiv ℝ (Real.log ∘ p) x‖ ≤ C*(1+‖x‖) ∧
    ‖fderiv ℝ (fderiv ℝ (Real.log ∘ p)) x‖ ≤ (C+C^2)*(1+‖x‖)^2 := by
  have hsp := hs.differentiable (by norm_num)
  have hD := hs.fderiv_right (m:=1) (by norm_num)
  have he : fderiv ℝ (Real.log ∘ p) = fun y => (p y)⁻¹ • fderiv ℝ p y := by
    funext y; exact ((hsp y).hasFDerivAt.log (pos y).ne').fderiv
  constructor
  · rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos x)).le]
    exact (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr (pos x)).le).trans_eq (by field_simp [(pos x).ne'])
  · let r := p x
    have hr : 0<r := pos x
    have hi : HasFDerivAt (fun y => (p y)⁻¹) (-(r^2)⁻¹ • fderiv ℝ p x) x := by
      have h' := (hasDerivAt_inv (pos x).ne').hasFDerivAt.comp x (hsp x).hasFDerivAt
      have hE : (ContinuousLinearMap.toSpanSingleton ℝ (-(r^2)⁻¹)).comp (fderiv ℝ p x) =
            -(r^2)⁻¹ • fderiv ℝ p x := by ext v; change fderiv ℝ p x v * (-(r^2)⁻¹) = -(r^2)⁻¹ * (fderiv ℝ p x v); exact mul_comm _ _
      rw [← hE]; exact h'
    have hpD := hD.differentiable_one x
    have hProd : fderiv ℝ (fun y => (p y)⁻¹ • fderiv ℝ p y) x =
      r⁻¹ • fderiv ℝ (fderiv ℝ p) x + (-(r^2)⁻¹ • fderiv ℝ p x).smulRight (fderiv ℝ p x) :=
      (hi.smul hpD.hasFDerivAt).fderiv
    rw [he,hProd]
    refine (norm_add_le (r⁻¹ • fderiv ℝ (fderiv ℝ p) x) ((-(r^2)⁻¹ • fderiv ℝ p x).smulRight (fderiv ℝ p x))).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (add_le_add (ContinuousLinearMap.opNorm_smul_le r⁻¹ (fderiv ℝ (fderiv ℝ p) x))
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le (-(r^2)⁻¹) (fderiv ℝ p x)) (norm_nonneg _))).trans ?_
    rw [norm_neg,
      Real.norm_of_nonneg (inv_pos.mpr hr).le,Real.norm_of_nonneg (inv_pos.mpr (sq_pos_of_pos hr)).le]
    have hh₁ : ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*r := h₁
    have hh₂ : ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ C*(1+‖x‖)^2*r := h₂
    change r⁻¹*‖fderiv ℝ (fderiv ℝ p) x‖ + ((r^2)⁻¹*‖fderiv ℝ p x‖)*‖fderiv ℝ p x‖ ≤ _
    calc
      _ ≤ r⁻¹*(C*(1+‖x‖)^2*r)+((r^2)⁻¹*(C*(1+‖x‖)*r))*(C*(1+‖x‖)*r) := by gcongr
      _ = _ := by field_simp [hr.ne']

end
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
theorem window (P : Measure E) [IsProbabilityMeasure P] {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C>0,∀ u∈Icc a b,∀x, ‖sc P u x‖≤C*(1+‖x‖) ∧
        ‖fderiv ℝ (sc P u) x‖≤(C+C^2)*(1+‖x‖)^2 := by
  obtain ⟨C,hC,h⟩ := heat_full_second_ratio P ha hab
  refine ⟨C,hC,fun u hu x=>?_⟩
  obtain ⟨hD,hpos⟩ := gaussian_density_contDiff_pos P (ha.trans_le hu.1)
  exact point hD hpos hC x (h u hu x).1 (h u hu x).2
end
end ColdStartV13.VisitWindowLogJet
#print axioms ColdStartV13.VisitWindowLogJet.window
