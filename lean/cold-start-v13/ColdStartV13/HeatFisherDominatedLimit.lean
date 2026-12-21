import ColdStartV13.HeatFisherEnvelopeAtoms
import ColdStartV13.HeatFisherEntropyEnvelope

/-!
# Genuine two-sided Fisher continuity without input moments

Common Gaussian domination and the entropic wider log-normalizer envelope
give an integrable majorant on every strictly positive time window, with
no second-moment assumption on either original law.
-/

namespace ColdStartV13.HeatFisherDominatedLimit

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation ColdStartV13.HeatTail
open ColdStartV13.HeatEndpoint ColdStartV13.HeatFisherLimit ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatFisherEnvelopeAtoms ColdStartV13.HeatFisherEntropyEnvelope
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_fisher_envelope%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem negLogNormalizer_nonneg (q : Measure E) [IsProbabilityMeasure q]
    {T : ℝ} (hT : 0 < T) (y : E) : 0 ≤ -Real.log (normalizer q T y) := by
  apply neg_nonneg.mpr
  apply Real.log_nonpos ((checked_fisher_envelope% HeatEquation normalizer_pos) q hT y).le
  unfold normalizer
  have h := integral_mono ((checked_fisher_envelope% HeatEquation integrable_weight) q hT y)
    (integrable_const (1:ℝ)) ((checked_fisher_envelope% HeatEquation weight_le_one) hT y)
  simpa using h

private theorem qDirectional_sq_le (q : Measure E) [IsProbabilityMeasure q]
    {a u T : ℝ} (ha : 0 < a) (hau : a ≤ u) (hut : u ≤ T) (y e : E) :
    (directional (fun z => Real.log (density q u z)) e y)^2 ≤
      (4*T/a^2)*‖e‖^2*(-Real.log (normalizer q T y)) := by
  have hu := ha.trans_le hau
  have hT := hu.trans_le hut
  have hZt := (checked_fisher_envelope% HeatEquation normalizer_pos) q hT y
  have hpow := Real.log_le_log (Real.rpow_pos_of_pos hZt _)
    (normalizer_pow_le q hu hut y)
  rw [Real.log_rpow hZt] at hpow
  have hlog : -Real.log (normalizer q u y) ≤
      (T/u)*(-Real.log (normalizer q T y)) := by linarith
  have hN := negLogNormalizer_nonneg q hT y
  have hR := posterior_radial_second_le_log_normalizer q hu y
  have hl : secondIntegral q u y/normalizer q u y ≤
      4*T*(-Real.log (normalizer q T y)) := by
    apply hR.trans
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4*u by positivity)
    calc
      (-4*u)*Real.log (normalizer q u y) = (4*u)*(-Real.log (normalizer q u y)) := by ring
      _ ≤ (4*u)*((T/u)*(-Real.log (normalizer q T y))) := h
      _ = 4*T*(-Real.log (normalizer q T y)) := by field_simp [hu.ne']
  have hv := directional_score_sq_le_posterior_radial q hu y e
  apply hv.trans
  calc
    ‖e‖^2*(secondIntegral q u y/normalizer q u y)/u^2 ≤
        ‖e‖^2*(4*T*(-Real.log (normalizer q T y)))/u^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) (sq_nonneg _)
    _ ≤ ‖e‖^2*(4*T*(-Real.log (normalizer q T y)))/a^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha)
      exact pow_le_pow_left₀ ha.le hau 2
    _ = (4*T/a^2)*‖e‖^2*(-Real.log (normalizer q T y)) := by ring

omit [FiniteDimensional ℝ E] in
private theorem density_le_wider (p : Measure E) [IsProbabilityMeasure p]
    {a u T : ℝ} (ha : 0 < a) (hau : a ≤ u) (hut : u ≤ T) (y : E) :
    density p u y ≤ (prefactor E a/prefactor E T)*density p T y := by
  have hu := ha.trans_le hau
  have hT := hu.trans_le hut
  have hPt := (checked_fisher_envelope% HeatEquation prefactor_pos) (E:=E) hT
  have hN := (checked_fisher_envelope% HeatEquation normalizer_mono) p hu hut y
  have hP := (checked_fisher_envelope% HeatEquation prefactor_anti) (E:=E) ha hau
  have hNu := (checked_fisher_envelope% HeatEquation normalizer_pos) p hu y
  have hPa := (checked_fisher_envelope% HeatEquation prefactor_pos) (E:=E) ha
  calc
    density p u y ≤ prefactor E a * normalizer p T y := mul_le_mul hP hN hNu.le hPa.le
    _ = (prefactor E a/prefactor E T)*density p T y := by
      unfold density
      field_simp [hPt.ne']

/-- An explicit nonnegative envelope for the full Fisher density, using
only kernel bounds and the wider reference's log-normalizer. -/
theorem fisherDensity_le_momentFree_envelope (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {a u b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (y : E) :
    fisherDensity (density p u) (density q u) y ≤
      (2*(Module.finrank ℝ E : ℝ)*(4/a+(4*(2*b)/a^2))*
        (prefactor E a/prefactor E (2*b))) *
        (density p (2*b) y * (1-Real.log (normalizer q (2*b) y))) := by
  have hu := ha.trans_le hau
  have hb := hu.trans_le hub
  let T := 2*b
  have hT : 0 < T := by dsimp [T]; positivity
  have huT : u ≤ T := by dsimp [T]; linarith only [hub,hb]
  let M := -Real.log (normalizer q T y)
  let R := prefactor E a / prefactor E T
  let C₁ := 4/a
  let C₂ := 4*T/a^2
  let D := density p T y
  have hM : 0 ≤ M := negLogNormalizer_nonneg q hT y
  have hR : 0 ≤ R := div_nonneg
    ((checked_fisher_envelope% HeatEquation prefactor_pos) (E:=E) ha).le
    ((checked_fisher_envelope% HeatEquation prefactor_pos) (E:=E) hT).le
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hD : 0 ≤ D := (gaussian_density_contDiff_pos p hT).2 y |>.le
  have hPu := (gaussian_density_contDiff_pos p hu).2 y |>.le
  let B := stdOrthonormalBasis ℝ E
  have hdir (i : Fin (Module.finrank ℝ E)) :
      directional (logRatio (density p u) (density q u)) (B i) y =
        directional (fun z => Real.log (density p u z)) (B i) y -
          directional (fun z => Real.log (density q u z)) (B i) y := by
    unfold directional logRatio
    have hp := gaussian_density_contDiff_pos p hu
    have hq := gaussian_density_contDiff_pos q hu
    rw [fderiv_fun_sub ((hp.1.differentiable (by norm_num) y).log (hp.2 y).ne')
      ((hq.1.differentiable (by norm_num) y).log (hq.2 y).ne'),sub_apply]
  have hB (i : Fin (Module.finrank ℝ E)) :
      density p u y*(directional (logRatio (density p u) (density q u)) (B i) y)^2 ≤
        2*(C₁+C₂)*R*(D*(1+M)) := by
    let P := directional (fun z => Real.log (density p u z)) (B i) y
    let Q := directional (fun z => Real.log (density q u z)) (B i) y
    have hp := directional_score_density_le_wider p ha hau hub y (B i)
    have hq := qDirectional_sq_le q ha hau huT y (B i)
    rw [B.orthonormal.norm_eq_one i,one_pow,mul_one] at hp hq
    change density p u y*P^2 ≤ (C₁*R)*D at hp
    change Q^2 ≤ C₂*M at hq
    have hq'' := (mul_le_mul_of_nonneg_left hq hPu).trans
      (mul_le_mul_of_nonneg_right (density_le_wider p ha hau huT y) (mul_nonneg hC₂ hM))
    change density p u y*Q^2 ≤ (R*D)*(C₂*M) at hq''
    have hpp : (P-Q)^2 ≤ 2*(P^2+Q^2) := by nlinarith [sq_nonneg (P+Q)]
    rw [hdir]
    change density p u y*(P-Q)^2 ≤ _
    apply (mul_le_mul_of_nonneg_left hpp hPu).trans
    have ha' := add_le_add hp hq''
    have hh := mul_le_mul_of_nonneg_left ha' (by norm_num : (2:ℝ) ≥ 0)
    have hprod := mul_nonneg (mul_nonneg hR hD)
      (add_nonneg hC₂ (mul_nonneg hC₁ hM))
    nlinarith only [hh,hprod]
  unfold fisherDensity
  rw [← (checked_fisher_envelope% RelativeDeBruijn squared_sum_directions) B,Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => hB i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [C₁,C₂,R,D,M,T]
  ring

/-- Genuine two-sided continuity of the actual Fisher along heat, under
finite input KL and only lower curvature h≥0. No prior moment hypothesis. -/
theorem relativeFisher_continuousAt_noMoments [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p] {W : E → ℝ} {h v : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hv : 0 < v)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    ContinuousAt (relativeFisher p (gibbs W)) v := by
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let a := v/2
  let b := 2*v
  let T := 2*b
  let C := 2*(Module.finrank ℝ E : ℝ)*(4/a+(4*T/a^2))*
    (prefactor E a/prefactor E T)
  have ha : 0 < a := by dsimp [a]; positivity
  have hT : 0 < T := by dsimp [T,b]; positivity
  have hN := heat_log_normalizer_integrable p hW hIW hh hsc hT hK
  have hInt : Integrable (fun y => density p T y*(1-Real.log (normalizer q T y)))
      (volume : Measure E) := by
    let : IsProbabilityMeasure (heatLaw p T) := isProbabilityMeasure_heatLaw p T
    have he := (integrable_const (1:ℝ)).add hN
    rw [heatLaw_eq_densityLaw p hT,densityLaw] at he
    have hpD := gaussian_density_contDiff_pos p hT
    have hw := hpD.1.continuous.measurable.ennreal_ofReal
    have h := (integrable_withDensity_iff_integrable_smul₀' hw.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp he
    refine h.congr (Eventually.of_forall fun y => ?_)
    change (ENNReal.ofReal (density p T y)).toReal * (1 + -Real.log (normalizer q T y)) =
      density p T y*(1-Real.log (normalizer q T y))
    rw [ENNReal.toReal_ofReal (hpD.2 y).le,sub_eq_add_neg]
  have hn : Ioo a b ∈ 𝓝 v := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  have hBd : ∀ᶠ t in 𝓝 v, ∀ᵐ y ∂(volume : Measure E),
      ‖fisherDensity (density p t) (density q t) y‖ ≤
        C*(density p T y*(1-Real.log (normalizer q T y))) := by
    filter_upwards [hn] with t ht
    filter_upwards with y
    have ht' := ha.trans ht.1
    have hPos : 0 ≤ fisherDensity (density p t) (density q t) y :=
      mul_nonneg ((gaussian_density_contDiff_pos p ht').2 y).le (sq_nonneg _)
    rw [Real.norm_of_nonneg hPos]
    exact fisherDensity_le_momentFree_envelope p q ha ht.1.le ht.2.le y
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ:=(volume : Measure E))
    (F:=fun t y => fisherDensity (density p t) (density q t) y)
    (f:=fun y => fisherDensity (density p v) (density q v) y)
    (fun y => C*(density p T y*(1-Real.log (normalizer q T y))))
    (Filter.mem_of_superset hn fun t ht => by
      have ht' := ha.trans ht.1
      exact (((gaussian_density_contDiff_pos p ht').1.continuous.measurable).mul
        ((measurable_fderiv ℝ (logRatio (density p t) (density q t))).norm.pow_const 2)).aestronglyMeasurable)
    hBd
    (hInt.const_mul C)
    (Eventually.of_forall fun y => fisherDensity_continuousAt_time p q hv y)
  rw [fisherDensity_integral_eq_heatLaw p q hv] at ht
  refine ht.congr' ?_
  filter_upwards [Ioi_mem_nhds hv] with t ht
  exact fisherDensity_integral_eq_heatLaw p q ht

end
end ColdStartV13.HeatFisherDominatedLimit
