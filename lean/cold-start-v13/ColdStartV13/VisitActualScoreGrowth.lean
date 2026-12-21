import ColdStartV13.HeatMixedJets
import ColdStartV13.VisitRetainedScoreMoment

/-! Polynomial envelopes on the genuine positive-time Gaussian score.
No pointwise tail on the prior is needed; normalized Gaussian moments
control the directional derivative in physical variance. -/
namespace ColdStartV13.VisitActualScoreGrowth
open Set MeasureTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatMixedJets
open ColdStartV13.HeatNoiseScore ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace
open private normalizer_pos from ColdStartV13.HeatEquation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual absolute score has linear growth, uniformly on any
closed positive variance window. -/
theorem gaussian_log_score_linear_growth (ρ : Measure E) [IsProbabilityMeasure ρ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > (0:ℝ), ∀ u ∈ Icc a b, ∀ y, ‖logDensityScore ρ u y‖ ≤ C*(1+‖y‖) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hC,h⟩ := spatial_window_bounds ρ ha hab
  refine ⟨C,hC,fun u hu y => ?_⟩
  have heq : (fun x => Real.log (density ρ u x)) = -(potential ρ u) := by
    ext x
    simp [potential]
  rw [logDensityScore, LinearIsometryEquiv.norm_map, heq, fderiv_neg, norm_neg]
  apply (fderiv ℝ (potential ρ u) y).opNorm_le_bound (by positivity)
  intro e
  by_cases h0 : e = 0
  · simp [h0]
  have he0 : 0 < ‖e‖ := norm_pos_iff.mpr h0
  let w := ‖e‖⁻¹ • e
  have hw : ‖w‖ = 1 := by
    simp [w,norm_smul,inv_mul_cancel₀ he0.ne']
  have he : e = ‖e‖ • w := by
    simp [w,smul_smul,mul_inv_cancel₀ he0.ne']
  have hh := (h u hu y w hw).1
  conv_lhs => rw [he]
  rw [map_smul,norm_smul,Real.norm_of_nonneg he0.le, Real.norm_eq_abs]
  change |fderiv ℝ (potential ρ u) y w| ≤ C*(1+‖y‖) at hh
  exact (mul_le_mul_of_nonneg_left hh he0.le).trans_eq (mul_comm _ _)

/-- Each fixed directional component of the actual heat-time score
derivative has cubic growth on a closed positive variance window. -/
theorem gaussian_directional_score_time_cubic (ρ : Measure E) [IsProbabilityMeasure ρ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (e : E) :
    ∃ C > (0:ℝ), ∀ u ∈ Icc a b, ∀ y,
      |deriv (fun t => directional (fun z => Real.log (density ρ t z)) e y) u| ≤
        C*(1+‖y‖)^3 := by
  obtain ⟨A,hA,h0⟩ := signedMoment_normalized_le ρ ha hab 0 e
  obtain ⟨B,hB,h1⟩ := signedMoment_normalized_le ρ ha hab 1 e
  obtain ⟨M,hM,h2⟩ := normalized_second_le_growth ρ ha hab
  let K := 1/a^2
  let L := 1/(2*a^3)
  let C := 1 + B*L + A*(K+M*L)
  refine ⟨C,by dsimp [C,K,L]; positivity,fun u hu y => ?_⟩
  let g := 1+‖y‖
  have hg : 1 ≤ g := by dsimp [g]; linarith [norm_nonneg y]
  have hg' : 0 ≤ g := zero_le_one.trans hg
  have hau : a ≤ u := hu.1
  have hup : 0 < u := ha.trans_le hau
  let Z := normalizer ρ u y
  have hZ : 0 < Z := normalizer_pos ρ hup y
  let S := secondIntegral ρ u y / Z
  have hS : 0 ≤ S := by
    apply div_nonneg _ hZ.le
    exact integral_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have hS' : S ≤ M*g^2 := h2 u hu y
  have hC0 : |signedMoment ρ u y e 0 / Z| ≤ A*g := by simpa [Z,g,growth1] using h0 u hu y
  have hC1 : |signedMoment ρ u y e 1 / Z| ≤ B*g^3 := h1 u hu y
  have hK : 1/u^2 ≤ K := one_div_le_one_div_of_le (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le hau _)
  have hL : 1/(2*u^3) ≤ L := one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hau _) (by norm_num))
  have hKg : K ≤ K*g^2 := le_mul_of_one_le_right (by dsimp [K]; positivity) (one_le_pow₀ hg)
  have hJ : 1/u^2 + S/(2*u^3) ≤ (K+M*L)*g^2 := by
    calc
      _ ≤ K + (M*g^2)*L := by
        rw [div_eq_mul_one_div S]
        exact add_le_add hK (mul_le_mul hS' hL (by positivity) (by positivity))
      _ ≤ K*g^2 + (M*g^2)*L := add_le_add_left hKg _
      _ = _ := by ring
  have hgEq : g*g^2 = g^3 := by ring
  rw [(log_density_directional_time_hasDerivAt ρ hup y e).deriv]
  change |signedMoment ρ u y e 1/(2*u^3*Z) -
    (signedMoment ρ u y e 0/Z)*(1/u^2+S/(2*u^3))| ≤ _
  have hEq : signedMoment ρ u y e 1/(2*u^3*Z) =
      (signedMoment ρ u y e 1/Z) * (1/(2*u^3)) := by ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(2*u^3)),
    abs_of_nonneg (by positivity : 0 ≤ 1/u^2 + S/(2*u^3))]
  calc
    _ ≤ (B*g^3)*L + (A*g)*((K+M*L)*g^2) :=
      add_le_add (mul_le_mul hC1 hL (by positivity) (by positivity))
        (mul_le_mul hC0 hJ (by positivity) (by positivity))
    _ = (B*L + A*(K+M*L))*g^3 := by ring
    _ ≤ C*g^3 := by gcongr; dsimp [C]; linarith

open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- The exact frozen-history next-position score and its directional
variance derivative have the stated polynomial pointwise envelopes
at the actual scheduled variance. -/
theorem scheduled_position_score_pointwise_growth {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) (ξ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ) :
    let v := (length (history j).1 (history j).2)^2
    let μ := (phaseLaw F depth ξ history (j+1)).map Prod.fst
    ∃ ρ : Measure (Space d), IsProbabilityMeasure ρ ∧ μ = heatLaw ρ v ∧
      (∃ C > (0:ℝ), ∀ y, ‖logDensityScore ρ v y‖ ≤ C*(1+‖y‖)) ∧
      ∀ e : Space d, ∃ C > (0:ℝ), ∀ y,
        |deriv (fun t => directional (fun z => Real.log (density ρ t z)) e y) v| ≤
          C*(1+‖y‖)^3 := by
  intro v μ
  obtain ⟨ρ,hρ,_,hμ⟩ := phaseLaw_is_heat_observation F depth ξ history j
  let : IsProbabilityMeasure ρ := hρ
  have hv : 0 < v := pow_pos (length_pos _ _) _
  refine ⟨ρ,hρ,hμ,?_,?_⟩
  · obtain ⟨C,hC,h⟩ := gaussian_log_score_linear_growth ρ hv le_rfl
    exact ⟨C,hC,h v ⟨le_rfl,le_rfl⟩⟩
  · intro e
    obtain ⟨C,hC,h⟩ := gaussian_directional_score_time_cubic ρ hv le_rfl e
    exact ⟨C,hC,h v ⟨le_rfl,le_rfl⟩⟩

end
end ColdStartV13.VisitActualScoreGrowth
#print axioms ColdStartV13.VisitActualScoreGrowth.gaussian_log_score_linear_growth
#print axioms ColdStartV13.VisitActualScoreGrowth.gaussian_directional_score_time_cubic

#print axioms ColdStartV13.VisitActualScoreGrowth.scheduled_position_score_pointwise_growth
