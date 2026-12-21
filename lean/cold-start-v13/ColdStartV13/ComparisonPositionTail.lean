import ColdStartV13.HeatDensitySourceTail
import ColdStartV13.ComparisonMomentStep

/-! # Input position law of each fixed-length comparison step

At every positive step the actual position law is the previous
pre-noise position convolved with its true Gaussian refresh. The
source-tail condition used in the shifted supporting plane therefore
follows once the comparison impulses are Lipschitz. -/
namespace ColdStartV13.ComparisonPositionTail
open MeasureTheory ProbabilityTheory
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatDensitySourceTail
open ColdStartV13.GibbsCurvature ColdStartV13.RelativeDeBruijn
open ColdStartV13.EntropyJacobian ColdStartV13.SourceShiftedPlane

noncomputable section

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_heat_gibbs (p : Measure E) [IsProbabilityMeasure p] {v : ℝ} (hv : 0 < v) :
    let U := HeatEquation.potential p v
    ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧ gibbs U = heatLaw p v := by
  intro U
  have hD := gaussian_density_contDiff_pos p hv
  have hC : ContDiff ℝ 2 U := (hD.1.log fun y => (hD.2 y).ne').neg
  have he : (fun y => Real.exp (-U y)) = density p v := by
    funext y
    change Real.exp (-(-Real.log (density p v y))) = density p v y
    rw [neg_neg,Real.exp_log (hD.2 y)]
  refine ⟨hC.of_le (by norm_num), ?_, ?_⟩
  · rw [he]
    exact density_integrable_volume p hv
  · rw [heatLaw_eq_densityLaw p hv]
    change densityLaw volume (normalizedDensity U) = _
    rw [heat_potential_density p hv]

theorem dirac_zero_exp_moment : HasMoment (Measure.dirac (0:E)) :=
  ⟨1,zero_lt_one,integrable_dirac (by simp)⟩

theorem standard_heat_representation : heatLaw (Measure.dirac (0:E)) 1 = stdGaussian E := by
  let g := stdGaussian E
  have he : (Measure.dirac (0:E)).prod g = g.map (fun y => ((0:E),y)) := by
    rw [Measure.dirac_prod]
  unfold heatLaw
  rw [Real.sqrt_one]
  change ((Measure.dirac (0:E)).prod g).map (fun z : E×E => z.1+(1:ℝ) • z.2) = g
  rw [he,Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def,one_smul,zero_add,Measure.map_id']

variable [NormedAddCommGroup R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

/-- All positive fixed-length phases, along with the Gaussian seed, have a
genuine normalized C¹ position potential with the numerator regularity
needed by the exact source-supporting-plane theorem. -/
theorem gaussianPhaseIterate_source_tail (q : ℕ → Measure R) (b : ℕ → ℝ) (ξ : ℝ)
    (W : ℕ → (E×E)×R → E) (hqP : ∀ n, IsProbabilityMeasure (q n))
    (hqM : ∀ n, HasMoment (q n)) (hW : ∀ n, ∃ K : NNReal, LipschitzWith K (W n))
    (hb : ∀ n, 0 < b n) (n : ℕ) :
    ∃ U : E → ℝ, ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧
      gibbs U = (gaussianPhaseIterate q b ξ W n).map Prod.fst ∧
      DensityTail (normalizedDensity U) := by
  have hHeat (p : Measure E) [IsProbabilityMeasure p] (hp : HasMoment p) {v : ℝ} (hv : 0 < v) :
      ∃ U : E → ℝ, ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧
        gibbs U = heatLaw p v ∧ DensityTail (normalizedDensity U) := by
    obtain ⟨a,ha,hExp⟩ := hp
    exact ⟨HeatEquation.potential p v,(actual_heat_gibbs p hv).1,
      (actual_heat_gibbs p hv).2.1,(actual_heat_gibbs p hv).2.2,
      heat_density_source_tail p ha hv hExp⟩
  cases n with
  | zero =>
    have h := hHeat (Measure.dirac 0) dirac_zero_exp_moment (v:=1) zero_lt_one
    rw [standard_heat_representation] at h
    change ∃ U : E → ℝ, ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧
      gibbs U = ((stdGaussian E).prod (stdGaussian E)).map Prod.fst ∧ _
    simpa only [Measure.map_fst_prod,measure_univ,one_smul] using h
  | succ n =>
    obtain ⟨p,hP,hM,h⟩ := gaussianPhaseIterate_position q b ξ W hqP hqM hW n (hb n).le
    let : IsProbabilityMeasure p := hP
    rw [h]
    exact hHeat p hM (sq_pos_of_pos (hb n))

end
end ColdStartV13.ComparisonPositionTail
