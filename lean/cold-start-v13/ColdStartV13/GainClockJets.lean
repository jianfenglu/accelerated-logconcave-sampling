import ColdStartV13.GainSkewFlow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Autonomous clock jets and their exact stationarity on the closed clock interval. -/

open MeasureTheory Filter Set
open scoped Topology

namespace ColdStartV13.GainClockJets
noncomputable section

variable {W Y : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Lie generator of the physical-clock velocity acting on an observable. -/
def clockLie (V : W → W) (Q : W → Y) (p : W) : Y := fderiv ℝ Q p (V p)

/-- Autonomy puts all successive clock derivatives on the observable. -/
def clockJet (V : W → W) (Q : W → Y) : ℕ → W → Y
  | 0 => Q
  | n+1 => clockLie V (clockJet V Q n)

theorem clockLie_contDiff (V : W→W) (Q : W→Y) {m : WithTop ℕ∞}
    (hV : ContDiff ℝ m V) (hQ : ContDiff ℝ (m+1) Q) :
    ContDiff ℝ m (clockLie V Q) :=
  (hQ.fderiv_right (m:=m) le_rfl).clm_apply hV

theorem clockJet_contDiff (V : W→W) (Q : W→Y) (n m : ℕ)
    (hV : ContDiff ℝ ((n+m-1:ℕ):WithTop ℕ∞) V)
    (hQ : ContDiff ℝ ((n+m:ℕ):WithTop ℕ∞) Q) :
    ContDiff ℝ (m:WithTop ℕ∞) (clockJet V Q n) := by
  induction n generalizing m with
  | zero => simpa only [Nat.zero_add,clockJet] using hQ
  | succ n ih =>
    have hEq : n+(m+1) = n+1+m := by omega
    have hV' : ContDiff ℝ ((n+(m+1)-1:ℕ):WithTop ℕ∞) V := by rwa [hEq]
    have hQ' : ContDiff ℝ ((n+(m+1):ℕ):WithTop ℕ∞) Q := by rwa [hEq]
    apply clockLie_contDiff V (clockJet V Q n)
    · exact hV.of_le (by exact_mod_cast (show m ≤ n+1+m-1 by omega))
    · simpa only [Nat.cast_add, Nat.cast_one] using ih (m+1) hV' hQ'

theorem clockJet_eq_iteratedDerivWithin (V : W→W) (Q : W→Y)
    {a b : ℝ} (hab : a < b) (Ψ : ℝ→W→W)
    (hΨ : ∀ t ∈ Icc a b, ∀ p, HasDerivAt (fun q => Ψ q p) (V (Ψ t p)) t)
    (n : ℕ) (hV : ContDiff ℝ ((n-1:ℕ):WithTop ℕ∞) V)
    (hQ : ContDiff ℝ (n:WithTop ℕ∞) Q) (p : W) :
    EqOn (iteratedDerivWithin n (fun u => Q (Ψ u p)) (Icc a b))
      (fun u => clockJet V Q n (Ψ u p)) (Icc a b) := by
  induction n with
  | zero => simp only [iteratedDerivWithin_zero,clockJet,eqOn_refl]
  | succ n ih =>
    have hle : (n:WithTop ℕ∞) ≤ ((n+1:ℕ):WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
    have hvle : ((n-1:ℕ):WithTop ℕ∞) ≤ ((n+1-1:ℕ):WithTop ℕ∞) := by
      exact_mod_cast (show n-1 ≤ n+1-1 by omega)
    have hPrev := ih (hV.of_le hvle) (hQ.of_le hle)
    intro t ht
    rw [iteratedDerivWithin_succ]
    have he : iteratedDerivWithin n (fun u => Q (Ψ u p)) (Icc a b) =ᶠ[𝓝[Icc a b] t]
        fun u => clockJet V Q n (Ψ u p) :=
      (eventually_mem_nhdsWithin (a:=t) (s:=Icc a b)).mono (fun u hu => hPrev hu)
    rw [he.derivWithin_eq (hPrev ht)]
    have hc : ContDiff ℝ 1 (clockJet V Q n) := by
      simpa only [Nat.cast_one] using clockJet_contDiff V Q n 1 hV hQ
    have hd := (hc.differentiable one_ne_zero (Ψ t p)).hasFDerivAt.comp_hasDerivAt t (hΨ t ht p)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ ht)

section Stationary
variable [MeasurableSpace W] [BorelSpace W]

/-- Exact Gaussian-measure reduction of the nth clock-jet square to
the same integrand at time zero. Its analytic input is only the
regularity needed for the indicated order (n), not differentiability
of the full flow in (p). -/
theorem clockJet_square_of_invariant (V : W→W) (Q : W→Y)
    (μ : Measure W) [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 < b) (Ψ : ℝ→W→W)
    (hΨ : ∀ t ∈ Icc 0 b, ∀ p, HasDerivAt (fun q => Ψ q p) (V (Ψ t p)) t)
    (hm : ∀ t ∈ Icc 0 b, Measure.map (Ψ t) μ = μ)
    (n : ℕ) (hV : ContDiff ℝ ((n-1:ℕ):WithTop ℕ∞) V)
    (hQ : ContDiff ℝ (n:WithTop ℕ∞) Q) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (∫ p, ‖iteratedDerivWithin n (fun u => Q (Ψ u p)) (Icc 0 b) t‖^2 ∂μ) =
      ∫ p, ‖clockJet V Q n p‖^2 ∂μ := by
  have hc : Continuous (clockJet V Q n) := by
    simpa only [Nat.add_zero,Nat.cast_zero,contDiff_zero] using clockJet_contDiff V Q n 0
      (by simpa only [Nat.add_zero] using hV) (by simpa only [Nat.add_zero] using hQ)
  have hg : Continuous (fun p => ‖clockJet V Q n p‖^2) := hc.norm.pow _
  have hμ : μ ≠ 0 := by
    intro he
    have h := congrArg (fun m : Measure W => m (univ : Set W)) he
    simp at h
  have hΨm : AEMeasurable (Ψ t) μ := by
    by_contra hn
    have h := (hm t ht).symm.trans (Measure.map_of_not_aemeasurable_of_ne_zero hn hμ)
    apply hn
    rw [h]
    exact aemeasurable_dirac
  calc
    _ = ∫ p, ‖clockJet V Q n (Ψ t p)‖^2 ∂μ :=
      integral_congr_ae (ae_of_all _ (fun p => by
        rw [clockJet_eq_iteratedDerivWithin V Q hb Ψ hΨ n hV hQ p ht]))
    _ = ∫ p, ‖clockJet V Q n p‖^2 ∂(Measure.map (Ψ t) μ) :=
      (integral_map hΨm hg.measurable.aestronglyMeasurable).symm
    _ = _ := by rw [hm t ht]

end Stationary

end
end ColdStartV13.GainClockJets
