import ColdStartV13.VisitCoefficientFinitePricing
namespace ColdStartV13.VisitCoefficientScaledPricing
open MeasureTheory
open ColdStartV13.VisitCoefficientFinitePricing
open scoped ENNReal
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

def scale (qMark a p χ : ℝ) := 4*qMark^2*(1+p+3)*χ^2*a

theorem raw_eq (qMark a p χ B H J : ℝ) (ha : 0<a) :
    B+4*(qMark*a)^2*(1+p+3)*χ^2*(H/a+J)=B+scale qMark a p χ*(H+a*J) := by
  unfold scale
  field_simp

theorem source (ρ : Measure Y) (U B H J : Y→ℝ) (a p χ qMark : ℝ) (ha : 0<a) (hp : 0≤p)
    (hB : Measurable B) (hH : Measurable H) (hJ : Measurable J)
    (b₀ : ∀ y,0≤B y) (h₀ : ∀ y,0≤H y) (j₀ : ∀ y,0≤J y)
    (Kh Kj : ℝ≥0∞) (hHC : (∫⁻ y,ENNReal.ofReal (H y) ∂ρ)≤Kh)
    (hJC : ENNReal.ofReal a*(∫⁻ y,ENNReal.ofReal (J y) ∂ρ)≤Kj)
    (h : let G := fun y=>B y+4*(qMark*a)^2*(1+p+3)*χ^2*(H y/a+J y)
      Integrable G ρ → Integrable U ρ ∧ (∫ y,U y ∂ρ)≤3*∫ y,G y ∂ρ) :
    Priced ρ U (3*((∫⁻ y,ENNReal.ofReal (B y) ∂ρ)+ENNReal.ofReal (scale qMark a p χ)*(Kh+Kj))) := by
  have hk : 0≤scale qMark a p χ := by unfold scale;positivity
  apply combine ρ U B H J ha.le hk hB hH hJ b₀ h₀ j₀ _ Kh Kj le_rfl hHC hJC
  simpa only [raw_eq qMark a p χ _ _ _ ha] using h

theorem unperturbed (ρ : Measure Y) (U B H : Y→ℝ) (a p χ qMark : ℝ) (ha : 0<a) (hp : 0≤p)
    (hB : Measurable B) (hH : Measurable H) (b₀ : ∀ y,0≤B y) (h₀ : ∀ y,0≤H y)
    (Kh : ℝ≥0∞) (hHC : (∫⁻ y,ENNReal.ofReal (H y) ∂ρ)≤Kh)
    (h : let G := fun y=>B y+4*(qMark*a)^2*(1+p+3)*χ^2*(H y/a)
      Integrable G ρ → Integrable U ρ ∧ (∫ y,U y ∂ρ)≤3*∫ y,G y ∂ρ) :
    Priced ρ U (3*((∫⁻ y,ENNReal.ofReal (B y) ∂ρ)+ENNReal.ofReal (scale qMark a p χ)*Kh)) := by
  have hz := source ρ U B H (fun _=>0) a p χ qMark ha hp hB hH measurable_const b₀ h₀ (fun _=>le_rfl) Kh 0 hHC (by simp)
  simpa only [add_zero] using hz (by simpa only [add_zero] using h)
end
end ColdStartV13.VisitCoefficientScaledPricing
#print axioms ColdStartV13.VisitCoefficientScaledPricing.source
#print axioms ColdStartV13.VisitCoefficientScaledPricing.unperturbed
