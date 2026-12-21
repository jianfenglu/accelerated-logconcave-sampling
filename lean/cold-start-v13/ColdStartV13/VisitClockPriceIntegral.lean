import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.OrderClosed

/-! Pass a genuine, nonnegative ridge energy through a finite precision
window and the selector χ.  The price is integrated before η→0. -/
namespace ColdStartV13.VisitClockPriceIntegral

open MeasureTheory Real Filter Set
open scoped ENNReal Topology
noncomputable section
variable {P : Type*} [MeasurableSpace P]

theorem selected_payoff_at_ridge (ρ : Measure P) [IsFiniteMeasure ρ]
    (hMass : ρ.real univ ≤ 1)
    {pay χ : P → ℝ} (hp : Integrable pay ρ) (hχ : Measurable χ)
    (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) {r : P → ℝ≥0∞} (hR : AEMeasurable r ρ)
    {m c K : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hE : (∫⁻ p, r p ∂ρ) ≤ ENNReal.ofReal K)
    (hPoint : ∀ᵐ p ∂ρ, r p ≠ ⊤ → pay p ≤ m+(1/2)*(r p).toReal+c) :
    (∫ p, χ p*pay p ∂ρ) ≤ m+(1/2)*K+c := by
  have hT : (∫⁻ p, r p ∂ρ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hRa := ae_lt_top' hR hT
  have hRI := integrable_toReal_of_lintegral_ne_top hR hT
  have hNorm : ∀ p, ‖χ p‖ ≤ 1 := fun p => by
    rw [Real.norm_of_nonneg (hB p).1]
    exact (hB p).2
  have hP : Integrable (fun p => χ p*pay p) ρ :=
    hp.bdd_mul hχ.aestronglyMeasurable (ae_of_all _ hNorm)
  have hP' : ∀ᵐ p ∂ρ, χ p*pay p ≤ m+(1/2)*(r p).toReal+c := by
    filter_upwards [hPoint,hRa] with p hp hr
    have hV : 0 ≤ m+(1/2)*(r p).toReal+c := by positivity
    exact (mul_le_mul_of_nonneg_left (hp hr.ne) (hB p).1).trans
      (mul_le_of_le_one_left hV (hB p).2)
  have hInt := integral_mono_ae hP (((integrable_const m).add (hRI.const_mul (1/2:ℝ))).add
    (integrable_const c)) hP'
  have hER : (∫ p, (r p).toReal ∂ρ) ≤ K := by
    rw [integral_toReal hR hRa]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq (ENNReal.toReal_ofReal hK)
  change (∫ p, χ p*pay p ∂ρ) ≤ ∫ p, m+(1/2)*(r p).toReal+c ∂ρ at hInt
  have hS : (∫ p, m+(1/2)*(r p).toReal+c ∂ρ) =
      ρ.real univ*m+(1/2)*(∫ p, (r p).toReal ∂ρ)+ρ.real univ*c := by
    have hS1 := integral_add ((integrable_const (μ:=ρ) m).add (hRI.const_mul (1/2:ℝ))) (integrable_const c)
    change (∫ p, m+(1/2)*(r p).toReal+c ∂ρ) =
      (∫ p, m+(1/2)*(r p).toReal ∂ρ)+(∫ _ : P, c ∂ρ) at hS1
    have hS2 := integral_add (integrable_const (μ:=ρ) m) (hRI.const_mul (1/2:ℝ))
    change (∫ p, m+(1/2)*(r p).toReal ∂ρ) =
      (∫ _ : P, m ∂ρ)+(∫ p, (1/2)*(r p).toReal ∂ρ) at hS2
    rw [hS1,hS2,integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
  rw [hS] at hInt
  exact hInt.trans (add_le_add (add_le_add (mul_le_of_le_one_left hm hMass)
    (mul_le_mul_of_nonneg_left hER (by norm_num))) (mul_le_of_le_one_left hc hMass))

theorem selected_payoff_unregularized (ρ : Measure P) [IsFiniteMeasure ρ]
    (hMass : ρ.real univ ≤ 1) {pay χ : P → ℝ}
    (hp : Integrable pay ρ) (hχ : Measurable χ)
    (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) {r : ℝ → P → ℝ≥0∞}
    {m c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    {K : ℝ → ℝ} {K₀ : ℝ} (hK : ∀ η, 0 < η → 0 ≤ K η)
    (hLim : Tendsto K (𝓝 0) (𝓝 K₀))
    (hR : ∀ η, 0 < η → AEMeasurable (r η) ρ)
    (hE : ∀ η, 0 < η → (∫⁻ p, r η p ∂ρ) ≤ ENNReal.ofReal (K η))
    (hPoint : ∀ η, 0 < η → ∀ᵐ p ∂ρ, r η p ≠ ⊤ → pay p ≤ m+(1/2)*(r η p).toReal+η*c) :
    (∫ p, χ p*pay p ∂ρ) ≤ m+(1/2)*K₀ := by
  have hη : ∀ η, 0 < η → (∫ p, χ p*pay p ∂ρ) ≤ m+(1/2)*K η+η*c :=
    fun η hη => selected_payoff_at_ridge ρ hMass hp hχ hB (hR η hη) hm
      (mul_nonneg hη.le hc) (hK η hη) (hE η hη) (hPoint η hη)
  have hT : Tendsto (fun η => m+(1/2)*K η+η*c) (𝓝[>] (0:ℝ)) (𝓝 (m+(1/2)*K₀)) := by
    have hc' : Tendsto (fun η : ℝ => η*c) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq,zero_mul] using ((continuous_id.mul_const c).continuousAt (x:=(0:ℝ))).tendsto
    have hmT : Tendsto (fun _ : ℝ => m) (𝓝 (0:ℝ)) (𝓝 m) := tendsto_const_nhds
    have hh := ((hmT.add (hLim.const_mul (1/2:ℝ))).add hc').mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [add_zero] using hh
  have hPos : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η ∈ Ioi 0 := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hT (hPos.mono (fun η hη' => hη η hη'))

end
end ColdStartV13.VisitClockPriceIntegral
