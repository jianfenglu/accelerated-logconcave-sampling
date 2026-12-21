import ColdStartV13.VisitTimeComparisonBounds

namespace ColdStartV13.VisitControllerWindowFTC
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitPathComparisonScalar
noncomputable section

/-- Length variable first, actual time second. These are the same
orientation and forward interval used by the precision/length brackets. -/
def Window (μ:Measure ℝ) (c:ℝ):Measure (ℝ×ℝ):=
  μ.prod (volume.restrict (Ioc 0 c))

def onPair (F:ℝ→ℝ→ℝ) (z:ℝ×ℝ):ℝ:=F z.2 z.1

theorem restrict_time (μ:Measure ℝ) [SFinite μ] {t c:ℝ} (ht:t∈Icc (0:ℝ) c)
    (F:ℝ→ℝ→ℝ) (H:Integrable (onPair F) (Window μ c)):
    (∀ᵐ s ∂μ,IntervalIntegrable (fun v=>F v s) volume 0 t) ∧
      Integrable (fun s=>∫v in (0:ℝ)..t,F v s) μ:=by
  have hle:Window μ t≤Window μ c:=
    Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)
  have h:=H.mono_measure hle
  constructor
  · filter_upwards [h.prod_right_ae] with s hs
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 hs
  · exact h.integral_prod_left.congr (ae_of_all _ (fun s=>
       (intervalIntegral.integral_of_le ht.1).symm))

theorem budget_prefix (μ:Measure ℝ) [SFinite μ] {t c:ℝ} (ht:t∈Icc (0:ℝ) c)
    (F:ℝ→ℝ→ℝ) (H:Integrable (onPair F) (Window μ c))
    (hpos:∀ᵐ s ∂μ,∀v∈Icc (0:ℝ) c,0≤F v s):
    timeAvg μ t F≤timeAvg μ c F:=by
  have hc:0≤c:=ht.1.trans ht.2
  have hT:=restrict_time μ ht F H
  have hC:=restrict_time μ (show c∈Icc (0:ℝ) c from ⟨hc,le_rfl⟩) F H
  apply integral_mono_ae hT.2 hC.2
  filter_upwards [hC.1,hpos] with s hs hp
  apply intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2 _ hs
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hp v ⟨hv.1.le,hv.2⟩

theorem integrate (μ:Measure ℝ) [IsFiniteMeasure μ] {t c:ℝ} (ht:t∈Icc (0:ℝ) c)
    (J K E:ℝ→ℝ→ℝ) (J₀:ℝ) (h₀:∀ᵐ s ∂μ,J 0 s=J₀)
    (hcont:∀ᵐ s ∂μ,ContinuousOn (fun t=>J t s) (Icc 0 c))
    (hD:∀ᵐ s ∂μ,∀r∈Ioo (0:ℝ) c,HasDerivAt (fun u=>J u s) (s*K r s+E r s) r)
    (hK:Integrable (onPair (fun v s=>s*K v s)) (Window μ c))
    (hE:Integrable (onPair E) (Window μ c)):
    |(∫s,J t s-J₀ ∂μ)-timeAvg μ t (fun v s=>s*K v s)|≤
      timeAvg μ c (fun v s=>|E v s|):=by
  have hK':=restrict_time μ ht _ hK
  have hE':=restrict_time μ ht _ hE
  have hA:Integrable (onPair (fun v s=>|E v s|)) (Window μ c):=hE.abs
  have hA':=restrict_time μ ht _ hA
  have hI:∀ᵐ s ∂μ,IntervalIntegrable (fun v=>s*K v s) volume 0 t ∧
      IntervalIntegrable (fun v=>E v s) volume 0 t ∧
      IntervalIntegrable (fun v=>|E v s|) volume 0 t:=hK'.1.and (hE'.1.and hA'.1)
  have h:=VisitTimeComparisonBounds.integrate_clock μ c t ht J J₀ K E h₀ hcont hD hI hK'.2 hE'.2 hA'.2
  exact h.trans (budget_prefix μ ht _ hA (ae_of_all _ (fun _ _ _=>abs_nonneg _)))
end
end ColdStartV13.VisitControllerWindowFTC
#print axioms ColdStartV13.VisitControllerWindowFTC.integrate
