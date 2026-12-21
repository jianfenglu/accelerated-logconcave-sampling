import ColdStartV13.V0903QuantitativeTerminalCoupon

/-! Integrate the four physical transfers without assuming the intermediate
signed means separately integrable. Absolute bills on the first, diagonal
and refreshed legs imply their L¹ statements. The time leg is one-sided;
its L¹ estimate is independent of its signed time-by-parts bound. -/
namespace ColdStartV13.V0903QuantitativeTerminalTelescope
open MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {S:Type*}[MeasurableSpace S]

theorem abs_paid (μ:Measure S)(f:S→ℝ)(mf:AEStronglyMeasurable f μ){K:ℝ}(hK:0≤K)
    (paid:(∫⁻s,ENNReal.ofReal |f s| ∂μ)≤ENNReal.ofReal K):
    Integrable f μ ∧ (∫s,f s ∂μ)≤K:=by
  have i:Integrable f μ:=⟨mf,(hasFiniteIntegral_iff_norm _).2 (by
    simpa only [Real.norm_eq_abs] using (lt_of_le_of_lt paid ENNReal.ofReal_lt_top))⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top paid
  rw [←ofReal_integral_eq_lintegral_ofReal i.abs (ae_of_all _ fun _=>abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _),ENNReal.toReal_ofReal hK] at h
  exact ⟨i,(integral_mono i i.abs (fun s=>le_abs_self (f s))).trans h⟩

/-- F, D, T, G charge respectively the two precision transfers, signed
time transfer, and actual OU refresh. The f-presented a.e. equalities
permit genuine Gaussian versions, not pointwise identification of versions. -/
theorem actual (μ:Measure S)(A B C P N:S→ℝ){F D T G:ℝ}(hF:0≤F)(hD:0≤D)(hG:0≤G)
    (m₁:AEStronglyMeasurable (A-B) μ)(m₂:AEStronglyMeasurable (B-C) μ)
    (i₃:Integrable (C-P) μ)(m₄:AEStronglyMeasurable (P-N) μ)
    (a₁:(∫⁻s,ENNReal.ofReal |A s-B s| ∂μ)≤ENNReal.ofReal F)
    (a₂:(∫⁻s,ENNReal.ofReal |B s-C s| ∂μ)≤ENNReal.ofReal D)
    (a₃:(∫s,C s-P s ∂μ)≤T)
    (a₄:(∫⁻s,ENNReal.ofReal |P s-N s| ∂μ)≤ENNReal.ofReal G):
    Integrable (A-N) μ ∧ (∫s,A s-N s ∂μ)≤F+D+T+G:=by
  obtain ⟨i₁,h₁⟩:=abs_paid μ (A-B) m₁ hF a₁
  obtain ⟨i₂,h₂⟩:=abs_paid μ (B-C) m₂ hD a₂
  obtain ⟨i₄,h₄⟩:=abs_paid μ (P-N) m₄ hG a₄
  have eq:A-N=(A-B)+(B-C)+(C-P)+(P-N):=by abel
  refine ⟨eq.symm ▸ (((i₁.add i₂).add i₃).add i₄),?_⟩
  change (∫s,(A-N) s ∂μ)≤_
  rw [eq,integral_add' ((i₁.add i₂).add i₃) i₄,integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) a₃) h₄
end
end ColdStartV13.V0903QuantitativeTerminalTelescope
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalTelescope.abs_paid
#assert_standard_axioms ColdStartV13.V0903QuantitativeTerminalTelescope.actual
