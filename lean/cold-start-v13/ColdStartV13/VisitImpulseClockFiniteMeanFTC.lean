import ColdStartV13.VisitImpulseLocalInstantaneous
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ColdStartV13.VisitImpulseClockFiniteMeanFTC
open Set MeasureTheory
open ColdStartV13.VisitImpulseClockMeasurable
open scoped Topology
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

/-- Integrate the genuine active rate on one fixed finite input law.
The time derivative and its envelope are pointwise in the input;
no simultaneous exceptional fibres are ever required for a later
fixed-time equality of signed conditional expectations. -/
theorem endpoint (ρ : Measure Y) [IsFiniteMeasure ρ]
    (j k : ℝ × Y → ℝ) (hj : Measurable j)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fun s => j (s,y)) (k (t,y)) t)
    (D : Y → ℝ) (hD : Integrable D ρ) (hD₀ : ∀ y, 0 ≤ D y)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖k (t,y)‖ ≤ D y)
    (hZero : ∀ y, j (0,y) = 0) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    Integrable (fun y => j (b,y)) ρ ∧
      (∫ y, j (b,y) ∂ρ) = ∫ t in (0 : ℝ)..b, ∫ y, k (t,y) ∂ρ := by
  let I := Icc (0 : ℝ) 1
  let T : Set (ℝ × Y) := Prod.fst ⁻¹' I
  let w := T.indicator k
  have hw : Measurable w := joint j hj I measurableSet_Icc k hd
  let vol := (volume : Measure ℝ).restrict (Ioc 0 b)
  let : IsFiniteMeasure vol := by unfold vol; infer_instance
  have hW (z : ℝ × Y) : ‖w z‖ ≤ D z.2 := by
    by_cases hz : z ∈ T
    · rw [show w z = k z from Set.indicator_of_mem hz _]
      exact hB z.1 hz z.2
    · rw [show w z = 0 from Set.indicator_of_notMem hz _, norm_zero]
      exact hD₀ z.2
  have hWI : Integrable w (vol.prod ρ) :=
    (hD.comp_snd vol).mono' hw.aestronglyMeasurable (ae_of_all _ hW)
  have hFt (y : Y) : (∫ t in (0 : ℝ)..b, w (t,y)) = j (b,y) := by
    have hwy : Measurable (fun t => w (t,y)) := hw.comp (measurable_id.prodMk measurable_const)
    have hI : IntervalIntegrable (fun t => w (t,y)) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1]
      exact (integrable_const (D y)).mono' hwy.aestronglyMeasurable (ae_of_all _ fun t => hW (t,y))
    have h' (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) b) : HasDerivAt (fun s => j (s,y)) (w (t,y)) t := by
      rw [uIcc_of_le hb.1] at ht
      have ht' : t ∈ I := ⟨ht.1,ht.2.trans hb.2⟩
      rw [show w (t,y) = k (t,y) from Set.indicator_of_mem (show (t,y) ∈ T from ht') _]
      exact hd t ht' y
    simpa only [hZero y,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' hI
  have hJ : Integrable (fun y => j (b,y)) ρ := by
    apply hWI.integral_prod_right.congr
    exact ae_of_all _ fun y => by
      change (∫ t, w (t,y) ∂vol) = j (b,y)
      simpa only [vol,intervalIntegral.integral_of_le hb.1] using hFt y
  have he : Function.uncurry (fun t y => w (t,y)) = w := funext (fun ⟨t,y⟩ => rfl)
  have hWS : Integrable (Function.uncurry (fun t y => w (t,y)))
      ((volume.restrict (uIoc (0 : ℝ) b)).prod ρ) := by
    rw [he,uIoc_of_le hb.1]
    exact hWI
  have hSwap := intervalIntegral_integral_swap (f:=fun t y => w (t,y)) hWS
  refine ⟨hJ,?_⟩
  rw [← integral_congr_ae (ae_of_all _ hFt), ← hSwap]
  apply intervalIntegral.integral_congr_Ioo_of_le hb.1
  intro t ht
  have ht' : t ∈ I := ⟨ht.1.le,ht.2.le.trans hb.2⟩
  apply integral_congr_ae
  exact ae_of_all _ fun y => Set.indicator_of_mem (show (t,y) ∈ T from ht') _

/-- The derivative of the actual mean at every interior clock, on
the same law used in the endpoint theorem. -/
theorem interior (ρ : Measure Y) [IsFiniteMeasure ρ]
    (j k : ℝ × Y → ℝ) (hj : Measurable j)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fun s => j (s,y)) (k (t,y)) t)
    (D : Y → ℝ) (hD : Integrable D ρ) (hD₀ : ∀ y, 0 ≤ D y)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖k (t,y)‖ ≤ D y)
    (hZero : ∀ y, j (0,y) = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ y, j (s,y) ∂ρ) (∫ y, k (t,y) ∂ρ) t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hJ := (endpoint ρ j k hj hd D hD hD₀ hB hZero ht').1
  exact local_mean ρ j k hj (Icc (0 : ℝ) 1) measurableSet_Icc
    (Icc_mem_nhds ht.1 ht.2) ht' hd D hD (ae_of_all _ fun y s hs => hB s hs y) hJ

end
end ColdStartV13.VisitImpulseClockFiniteMeanFTC
#print axioms ColdStartV13.VisitImpulseClockFiniteMeanFTC.endpoint
#print axioms ColdStartV13.VisitImpulseClockFiniteMeanFTC.interior
