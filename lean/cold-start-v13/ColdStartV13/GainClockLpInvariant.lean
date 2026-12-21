import ColdStartV13.GainClockJets

/-! A measure-preserving clock does not change either Lp membership or
the extended seminorm. This complements the ordinary-square identity,
which on its own makes no assertion of integrability. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace ColdStartV13.GainClockLpInvariant
open ColdStartV13.GainClockJets

noncomputable section

variable {W Y : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SecondCountableTopology Y]

omit [NormedSpace ℝ W] in
theorem aeMeasurable_of_same_map (μ : Measure W) [IsProbabilityMeasure μ] (S : W→W)
    (hS : Measure.map S μ = μ) : AEMeasurable S μ := by
  have hμ : μ ≠ 0 := by
    intro he
    have h := congrArg (fun m : Measure W => m (univ : Set W)) he
    simp at h
  by_contra hn
  have h := hS.symm.trans (Measure.map_of_not_aemeasurable_of_ne_zero hn hμ)
  apply hn
  rw [h]
  exact aemeasurable_dirac

theorem clockJet_Lp_of_invariant (V : W→W) (Q : W→Y)
    (μ : Measure W) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b) (Ψ : ℝ→W→W)
    (hΨ : ∀ t ∈ Icc 0 b, ∀ p, HasDerivAt (fun q => Ψ q p) (V (Ψ t p)) t)
    (hm : ∀ t ∈ Icc 0 b, Measure.map (Ψ t) μ = μ)
    (n : ℕ) (hV : ContDiff ℝ ((n-1:ℕ):WithTop ℕ∞) V)
    (hQ : ContDiff ℝ (n:WithTop ℕ∞) Q) {t : ℝ} (ht : t ∈ Icc 0 b)
    (p : ℝ≥0∞) :
    let D := fun z => iteratedDerivWithin n (fun u => Q (Ψ u z)) (Icc 0 b) t
    (MemLp D p μ ↔ MemLp (clockJet V Q n) p μ) ∧
      eLpNorm D p μ = eLpNorm (clockJet V Q n) p μ := by
  intro D
  have hD : D = clockJet V Q n ∘ Ψ t :=
    funext (fun z => clockJet_eq_iteratedDerivWithin V Q hb Ψ hΨ n hV hQ z ht)
  have hc : Continuous (clockJet V Q n) := by
    simpa only [Nat.add_zero,Nat.cast_zero,contDiff_zero] using clockJet_contDiff V Q n 0
      (by simpa only [Nat.add_zero] using hV) (by simpa only [Nat.add_zero] using hQ)
  have hG : AEStronglyMeasurable (clockJet V Q n) (Measure.map (Ψ t) μ) :=
    hc.stronglyMeasurable.aestronglyMeasurable
  have hS := aeMeasurable_of_same_map μ (Ψ t) (hm t ht)
  refine ⟨?_,?_⟩
  · rw [hD,← memLp_map_measure_iff hG hS,hm t ht]
  · rw [hD,← eLpNorm_map_measure hG hS,hm t ht]

end
end ColdStartV13.GainClockLpInvariant
