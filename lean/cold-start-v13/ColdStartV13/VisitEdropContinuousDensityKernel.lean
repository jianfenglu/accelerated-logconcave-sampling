import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic

namespace ColdStartV13.VisitEdropContinuousDensityKernel
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
variable {E A : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace A]

def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)

def quotient (μ ν : Measure E) (n : ℕ) (x : E) : ℝ :=
  (ν (Metric.ball x (radius n))).toReal/(μ (Metric.ball x (radius n))).toReal

omit [SecondCountableTopology E] in
theorem point_limit (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.IsOpenPosMeasure]
    (k : E→ℝ) (hk : Continuous k) (hK : ∀z,0≤k z)
    (hν : ν=μ.withDensity (fun z=>ENNReal.ofReal (k z))) (x : E) :
    Tendsto (fun n=>quotient μ ν n x) atTop (𝓝 (k x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hClose⟩ := Metric.continuousAt_iff.mp (hk.continuousAt (x:=x)) (ε/2) (by linarith)
  have hR : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRn : ∀ᶠ n in atTop,radius n<δ := hR.eventually (gt_mem_nhds hδ)
  filter_upwards [hRn] with n hn
  let B := Metric.ball x (radius n)
  let l := max 0 (k x-ε/2)
  let u := k x+ε/2
  have hl : 0≤l := le_max_left _ _
  have hu : 0≤u := by dsimp [u]; linarith [hK x]
  have hRpos : 0<radius n := by unfold radius; positivity
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBand : ∀ᵐ z ∂μ.restrict B,l≤k z ∧ k z≤u := by
    filter_upwards [ae_restrict_mem hB] with z hz
    have hz' : dist z x<δ := (Metric.mem_ball.mp hz).trans hn
    have hh := hClose hz'
    rw [Real.dist_eq,abs_lt] at hh
    refine ⟨max_le (hK z) (by linarith [hh.1]),?_⟩
    change k z≤k x+ε/2
    linarith [hh.2]
  have hLo : ENNReal.ofReal l * μ B ≤ ν B := by
    rw [hν,withDensity_apply _ hB]
    have h := lintegral_mono_ae (hBand.mono
      (fun z hz=>ENNReal.ofReal_le_ofReal hz.1))
    simpa only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      mul_comm] using h
  have hHi : ν B ≤ ENNReal.ofReal u * μ B := by
    rw [hν,withDensity_apply _ hB]
    have h := lintegral_mono_ae (hBand.mono
      (fun z hz=>ENNReal.ofReal_le_ofReal hz.2))
    simpa only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      mul_comm] using h
  have hμP : 0<(μ B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x hRpos).ne' (measure_ne_top _ _)
  have hLoR : l*(μ B).toReal≤(ν B).toReal := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl] using
      ENNReal.toReal_mono (measure_ne_top ν B) hLo
  have hHiR : (ν B).toReal≤u*(μ B).toReal := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hu] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ B)) hHi
  change dist ((ν B).toReal/(μ B).toReal) (k x) < ε
  rw [Real.dist_eq,abs_lt]
  have hLow := (le_div_iff₀ hμP).2 hLoR
  have hHigh := (div_le_iff₀ hμP).2 hHiR
  have hl' : k x-ε/2≤l := le_max_right _ _
  exact ⟨by linarith,by linarith [show u=k x+ε/2 from rfl]⟩

theorem quotient_measurable (μ : Measure E) [IsFiniteMeasure μ]
    (κ : Kernel A E) [IsFiniteKernel κ] (n : ℕ) :
    Measurable (fun z : A×E=>quotient μ (κ z.1) n z.2) := by
  let B : Set ((A×E)×E) := {z | dist z.2 z.1.2<radius n}
  have hB : MeasurableSet B := measurableSet_lt
    (measurable_snd.dist (measurable_snd.comp measurable_fst)) measurable_const
  let K : Kernel (A×E) E := κ.comap (Prod.fst : A×E→A)
    (show Measurable (Prod.fst : A×E→A) from measurable_fst)
  let C : Kernel (A×E) E := Kernel.const (A×E) μ
  have hK := Kernel.measurable_kernel_prodMk_left (κ:=K) hB
  have hC := Kernel.measurable_kernel_prodMk_left (κ:=C) hB
  have hN : (fun z=>K z (Prod.mk z ⁻¹' B)) =
      fun z : A×E=>κ z.1 (Metric.ball z.2 (radius n)) := by
    funext z
    change κ z.1 (Prod.mk z ⁻¹' B) = _
    rfl
  have hD : (fun z=>C z (Prod.mk z ⁻¹' B)) =
      fun z : A×E=>μ (Metric.ball z.2 (radius n)) := by
    funext z
    change μ (Prod.mk z ⁻¹' B) = _
    rfl
  rw [hN] at hK
  rw [hD] at hC
  exact hK.ennreal_toReal.div hC.ennreal_toReal

/-- Any continuous fibrewise density of one genuine measurable kernel
has a jointly Borel version with the same exact pointwise values. In
particular no arbitrary choice of original finite-precision fibres can
change measurable scores in the clock integral. -/
theorem density_measurable (μ : Measure E) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (κ : Kernel A E) [IsFiniteKernel κ] (k : A→E→ℝ)
    (hk : ∀a,Continuous (k a)) (hK : ∀a z,0≤k a z)
    (hκ : ∀a,κ a=μ.withDensity (fun z=>ENNReal.ofReal (k a z))) :
    Measurable (Function.uncurry k) :=
  measurable_of_tendsto_metrizable (quotient_measurable μ κ) (tendsto_pi_nhds.mpr
    (fun z=>point_limit μ (κ z.1) (k z.1) (hk z.1) (hK z.1) (hκ z.1) z.2))

end
end ColdStartV13.VisitEdropContinuousDensityKernel
#print axioms ColdStartV13.VisitEdropContinuousDensityKernel.point_limit
#print axioms ColdStartV13.VisitEdropContinuousDensityKernel.quotient_measurable
#print axioms ColdStartV13.VisitEdropContinuousDensityKernel.density_measurable
