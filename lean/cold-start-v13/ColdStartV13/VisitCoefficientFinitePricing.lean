import ColdStartV13.VisitCoefficientSliceBudget
import ColdStartV13.VisitCoefficientOrbitCharge
/-! Positive finite-slice pricing, without a finiteness or Bochner-core
hypothesis on exceptional prior/precision/length fibres. -/
namespace ColdStartV13.VisitCoefficientFinitePricing
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

def Priced (ρ : Measure Y) (U : Y→ℝ) (K : ℝ≥0∞) : Prop :=
  K≠⊤ → Integrable U ρ ∧ ENNReal.ofReal (∫ y,U y ∂ρ)≤K

theorem Priced.mono {ρ : Measure Y} {U : Y→ℝ} {A B : ℝ≥0∞} (h : Priced ρ U A) (hle : A≤B) :
    Priced ρ U B := by
  intro hB
  obtain ⟨hi,hp⟩ := h (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hB)).ne
  exact ⟨hi,hp.trans hle⟩

theorem Priced.lintegral {ρ : Measure Y} {U : Y→ℝ} {A : ℝ≥0∞} (h : Priced ρ U A) (hn : ∀ y,0≤U y) :
    (∫⁻ y,ENNReal.ofReal (U y) ∂ρ)≤A := by
  by_cases ha : A=⊤
  · simp [ha]
  obtain ⟨hi,hp⟩ := h ha
  rwa [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]

theorem from_real (ρ : Measure Y) (U G : Y→ℝ) (hG : Measurable G) (h0 : ∀y,0≤G y)
    (h : Integrable G ρ → Integrable U ρ ∧ (∫ y,U y ∂ρ)≤3*∫ y,G y ∂ρ) :
    Priced ρ U (3*∫⁻ y,ENNReal.ofReal (G y) ∂ρ) := by
  intro hK
  have hfin : (∫⁻ y,ENNReal.ofReal (G y) ∂ρ)≠∞ := by
    intro he
    simp [he] at hK
  have hi : Integrable G ρ := by
    refine ⟨hG.aestronglyMeasurable,?_⟩
    change (∫⁻ y,‖G y‖ₑ ∂ρ)<∞
    simpa only [Real.enorm_eq_ofReal (h0 _)] using lt_top_iff_ne_top.mpr hfin
  obtain ⟨hu,hp⟩ := h hi
  refine ⟨hu,(ENNReal.ofReal_le_ofReal hp).trans_eq ?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  norm_num

theorem combine (ρ : Measure Y) (U B H J : Y→ℝ) {a k : ℝ} (ha : 0≤a) (hk : 0≤k)
    (hB : Measurable B) (hH : Measurable H) (hJ : Measurable J)
    (b₀ : ∀ y,0≤B y) (h₀ : ∀ y,0≤H y) (j₀ : ∀ y,0≤J y)
    (Kb Kh Kj : ℝ≥0∞)
    (hBC : (∫⁻ y,ENNReal.ofReal (B y) ∂ρ)≤Kb) (hHC : (∫⁻ y,ENNReal.ofReal (H y) ∂ρ)≤Kh)
    (hJC : ENNReal.ofReal a*(∫⁻ y,ENNReal.ofReal (J y) ∂ρ)≤Kj)
    (hnative : let G := fun y=>B y+k*(H y+a*J y)
      Integrable G ρ → Integrable U ρ ∧ (∫ y,U y ∂ρ)≤3*∫ y,G y ∂ρ) :
    Priced ρ U (3*(Kb+ENNReal.ofReal k*(Kh+Kj))) := by
  let G := fun y=>B y+k*(H y+a*J y)
  have hgn (y) : 0≤G y := add_nonneg (b₀ _) (mul_nonneg hk (add_nonneg (h₀ _) (mul_nonneg ha (j₀ _))))
  have hgm : Measurable G := hB.add (measurable_const.mul (hH.add (measurable_const.mul hJ)))
  apply (from_real ρ U G hgm hgn hnative).mono
  apply mul_le_mul_right
  simp only [G,ENNReal.ofReal_add (b₀ _) (mul_nonneg hk (add_nonneg (h₀ _) (mul_nonneg ha (j₀ _)))),
    ENNReal.ofReal_mul hk,ENNReal.ofReal_add (h₀ _) (mul_nonneg ha (j₀ _)),ENNReal.ofReal_mul ha]
  rw [lintegral_add_left hB.ennreal_ofReal,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hH.ennreal_ofReal,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add hBC (mul_le_mul_right (add_le_add hHC hJC) _)
end
end ColdStartV13.VisitCoefficientFinitePricing
#print axioms ColdStartV13.VisitCoefficientFinitePricing.combine
