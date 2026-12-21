import ColdStartV13.ClockSurvivalTablePrice
import ColdStartV13.OuterTableColumns
namespace ColdStartV13.V0806TwoPrices
open Set MeasureTheory
open ColdStartV13.VisitLengthDensity (hi)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section

/-- Combine a selected output bank with a signed terminal charge when
the signed charge has a joint Borel representative. No joint Borel
choice of all precision densities is needed. -/
theorem actual (d : ℕ) (L : ℝ) (step : ℕ) (T A B : ℝ→ℝ→ℝ≥0∞) (B₀ : ℝ×ℝ→ℝ≥0∞) (hB : Measurable B₀)
    (hEq : ∀s∈Icc (0:ℝ) (1/16),∀p,B₀ (s,p)=B s (max 10 p)) {K U V : ℝ≥0∞} (hK : K≠⊤)
    (hT : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→T s p≤K*(A s p+B s p))
    (hA : (∫⁻s,∫⁻p,A s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step)≤U)
    (hC : (∫⁻s,∫⁻p,B s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step)≤V) :
    (∫⁻s,∫⁻p,T s (max 10 p) ∂bracketMeasure L ∂survivalMeasure d step)≤K*(U+V) := by
  have support : ∀ᵐ s ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) := by
    have hs : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
      (ae_restrict_mem measurableSet_Ioo).mono (fun _ h=>⟨h.1.le,h.2.le⟩)
    exact (withDensity_absolutelyContinuous _ _).ae_le hs
  let : SFinite (bracketMeasure L) := by unfold bracketMeasure; infer_instance
  have hm (s : ℝ) : Measurable (fun p : ℝ=>B₀ (s,p)) := hB.comp (measurable_const.prodMk measurable_id)
  have houter : Measurable (fun s : ℝ=>∫⁻p,B₀ (s,p) ∂bracketMeasure L) := hB.lintegral_prod_right'
  have hB₀ : (∫⁻s,∫⁻p,B₀ (s,p) ∂bracketMeasure L ∂survivalMeasure d step)≤V := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hC
    filter_upwards [support] with s hs
    exact lintegral_congr (hEq s hs)
  calc
    _≤∫⁻s,K*((∫⁻p,A s (max 10 p) ∂bracketMeasure L)+∫⁻p,B₀ (s,p) ∂bracketMeasure L)
        ∂survivalMeasure d step := by
      apply lintegral_mono_ae
      filter_upwards [support] with s hs
      rw [←lintegral_add_right _ (hm s),←lintegral_const_mul' _ _ hK]
      exact lintegral_mono (fun p=>by rw [hEq s hs]; exact hT s hs _ (le_max_left 10 p))
    _≤_ := by
      rw [lintegral_const_mul' _ _ hK,lintegral_add_right _ houter]
      exact mul_le_mul_right (add_le_add hA hB₀) K

#print axioms actual
end
end ColdStartV13.V0806TwoPrices
