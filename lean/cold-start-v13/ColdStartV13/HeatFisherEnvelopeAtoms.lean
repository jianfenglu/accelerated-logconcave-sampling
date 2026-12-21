import ColdStartV13.HeatFisherLimit
import Mathlib.Analysis.Convex.Integral

/-!
# Moment-free Gaussian bounds used by a left Fisher limit

A power-Jensen comparison and a posterior exponential-Jensen bound
control the reference score by a wider variance's log-normalizer. The
numerator-squared score times its density has an ordinary density envelope.
-/

namespace ColdStartV13.HeatFisherEnvelopeAtoms

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatMixedJets ColdStartV13.RelativeDeBruijn
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_envelope_donor%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Ratios of Gaussian normalizers from positive kernel powers. -/
theorem normalizer_pow_le (p : Measure E) [IsProbabilityMeasure p]
    {u T : ℝ} (hu : 0 < u) (hut : u ≤ T) (y : E) :
    normalizer p T y ^ (T/u) ≤ normalizer p u y := by
  have hT := hu.trans_le hut
  have hge : 1 ≤ T/u := (le_div_iff₀ hu).2 (by simpa using hut)
  have hEq : (fun x => weight T y x ^ (T/u)) = weight u y := by
    funext x
    unfold weight
    rw [← Real.exp_mul]
    congr 1
    field_simp [hu.ne',hT.ne']
  have h := (convexOn_rpow hge).map_integral_le
    (Real.continuous_rpow_const (zero_le_one.trans hge)).continuousOn isClosed_Ici
    (μ:=p) (f:=weight T y) (Eventually.of_forall fun x => Real.exp_nonneg _)
    ((checked_envelope_donor% HeatEquation integrable_weight) p hT y)
    (show Integrable (fun x => weight T y x^(T/u)) p from
      hEq.symm ▸ (checked_envelope_donor% HeatEquation integrable_weight) p hu y)
  change normalizer p T y^(T/u) ≤ ∫ x, weight T y x^(T/u) ∂p at h
  rw [hEq] at h
  exact h

/-- Entropic control of the posterior radial second moment, independent
of all prior moments. The factor four is immaterial to the envelope. -/
theorem posterior_radial_second_le_log_normalizer (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y : E) :
    secondIntegral p u y / normalizer p u y ≤ -4*u*Real.log (normalizer p u y) := by
  let P := posterior p u y
  obtain ⟨hp,hM,_,_⟩ := (checked_envelope_donor% HeatTail posterior_moments) p hu y
  let : IsProbabilityMeasure P := hp
  let g := fun x : E => ‖x-y‖^2/(4*u)
  have hP : Integrable g P := by
    have h := (memLp_two_iff_integrable_sq_norm (continuous_id.sub continuous_const).aestronglyMeasurable).1
      (hM.sub (memLp_const y))
    exact h.div_const _
  have hw : ∀ x : E, weight u y x * Real.exp (g x) = weight (2*u) y x := by
    intro x
    unfold weight g
    rw [← Real.exp_add]
    congr 1
    field_simp [hu.ne']
    ring
  have hEx : Integrable (fun x => Real.exp (g x)) P := by
    unfold P posterior
    apply (integrable_tilted_iff ((checked_envelope_donor% HeatEquation integrable_weight) p hu y) _).2
    change Integrable (fun x => weight u y x * Real.exp (g x)) p
    simp_rw [hw]
    exact (checked_envelope_donor% HeatEquation integrable_weight) p (show 0 < 2*u by positivity) y
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun x : E => mem_univ (g x)) hP hEx
  change Real.exp (∫ x, g x ∂P) ≤ ∫ x, Real.exp (g x) ∂P at hJ
  have hE : (∫ x, Real.exp (g x) ∂P) = normalizer p (2*u) y / normalizer p u y := by
    unfold P posterior
    rw [integral_tilted]
    unfold normalizer
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change weight u y x / normalizer p u y * Real.exp (g x) =
        weight (2*u) y x / normalizer p u y
      rw [div_mul_eq_mul_div,hw]
  have hZ : 0 < normalizer p u y := (checked_envelope_donor% HeatEquation normalizer_pos) p hu y
  have hZ' : normalizer p (2*u) y ≤ 1 := by
    unfold normalizer
    calc
      (∫ x, weight (2*u) y x ∂p) ≤ ∫ _x, (1:ℝ) ∂p :=
        integral_mono ((checked_envelope_donor% HeatEquation integrable_weight) p
          (show 0 < 2*u by positivity) y) (integrable_const _)
          ((checked_envelope_donor% HeatEquation weight_le_one) (show 0 < 2*u by positivity) y)
      _ = 1 := by simp
  rw [hE] at hJ
  have hlog := Real.log_le_log (Real.exp_pos _)
    (hJ.trans (div_le_div_of_nonneg_right hZ' hZ.le))
  rw [Real.log_exp,Real.log_div one_ne_zero hZ.ne',Real.log_one,zero_sub] at hlog
  have hE' : (∫ x, g x ∂P) = (secondIntegral p u y / normalizer p u y)/(4*u) := by
    unfold P posterior
    rw [integral_tilted]
    unfold normalizer secondIntegral
    rw [← integral_div,← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change weight u y x / normalizer p u y * (‖x-y‖^2/(4*u)) =
        weight u y x*‖x-y‖^2/normalizer p u y/(4*u)
      ring
  rw [hE',div_le_iff₀ (by positivity)] at hlog
  linarith only [hlog]

/-- Each squared directional score is bounded by the normalized radial
second moment. Posterior covariance positivity is the Jensen step. -/
theorem directional_score_sq_le_posterior_radial (p : Measure E) [IsProbabilityMeasure p]
    {u : ℝ} (hu : 0 < u) (y e : E) :
    (directional (fun z => Real.log (density p u z)) e y)^2 ≤
      ‖e‖^2*(secondIntegral p u y / normalizer p u y)/u^2 := by
  let P := posterior p u y
  obtain ⟨hP,hM,hD,_⟩ := (checked_envelope_donor% HeatTail posterior_moments) p hu y
  let : IsProbabilityMeasure P := hP
  have hs := (checked_envelope_donor% HeatTail posterior_shift_second) hM y e
  have hX := hM.sub (memLp_const y)
  have hRad : Integrable (fun x => ‖x-y‖^2) P :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
  have hInner : Integrable (fun x => (inner ℝ e (x-y))^2) P := (hX.const_inner e).integrable_sq
  have hI := integral_mono hInner (hRad.const_mul (‖e‖^2)) (fun x => by
    rw [← mul_pow]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm e (x-y)) 2)
  rw [integral_const_mul,← hs] at hI
  have hs' : (inner ℝ (y-(∫ x, x ∂P)) e)^2 ≤
      (inner ℝ (y-(∫ x, x ∂P)) e)^2 + covarianceBilin P e e :=
    le_add_of_nonneg_right (covarianceBilin_self_nonneg (μ:=P) e)
  have he := hs'.trans hI
  have hR : (∫ x, ‖x-y‖^2 ∂P) = secondIntegral p u y / normalizer p u y := by
    unfold P posterior
    rw [integral_tilted]
    unfold normalizer secondIntegral
    rw [← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change weight u y x / normalizer p u y * ‖x-y‖^2 =
        weight u y x*‖x-y‖^2/normalizer p u y
      ring
  rw [hR] at he
  have hPot : (fun z => Real.log (density p u z)) = -potential p u := by
    ext z
    simp [potential]
  rw [hPot,directional,fderiv_neg,neg_apply,neg_sq,hD,div_pow]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

/-- The own-score squared times the density is uniformly bounded by a
constant multiple of the density at wider variance 2b. -/
theorem directional_score_density_le_wider (p : Measure E) [IsProbabilityMeasure p]
    {a u b : ℝ} (ha : 0 < a) (hau : a ≤ u) (hub : u ≤ b) (y e : E) :
    density p u y*(directional (fun z => Real.log (density p u z)) e y)^2 ≤
      ((4/a)*(prefactor E a/prefactor E (2*b))*‖e‖^2)*density p (2*b) y := by
  have hu := ha.trans_le hau
  have hb := hu.trans_le hub
  have hA := directional_score_sq_le_posterior_radial p hu y e
  have hZ : 0 < normalizer p u y := (checked_envelope_donor% HeatEquation normalizer_pos) p hu y
  have hp : 0 < prefactor E u := (checked_envelope_donor% HeatEquation prefactor_pos) hu
  have hpB : 0 < prefactor E (2*b) :=
    (checked_envelope_donor% HeatEquation prefactor_pos) (show 0 < 2*b by positivity)
  apply (mul_le_mul_of_nonneg_left hA ((gaussian_density_contDiff_pos p hu).2 y).le).trans
  calc
    density p u y*(‖e‖^2*(secondIntegral p u y/normalizer p u y)/u^2) =
        ‖e‖^2 * (prefactor E u * secondIntegral p u y/u^2) := by
      unfold density
      field_simp [hZ.ne']
    _ ≤ ‖e‖^2 * (prefactor E u * ((4*u)*normalizer p (2*b) y)/u^2) := by
      gcongr
      exact (checked_envelope_donor% HeatEquation secondIntegral_le_wider) p hu hub y
    _ = ‖e‖^2 * ((4/u) * prefactor E u * normalizer p (2*b) y) := by field_simp [hu.ne']
    _ ≤ ‖e‖^2 * ((4/a) * prefactor E a * normalizer p (2*b) y) := by
      have hN := (checked_envelope_donor% HeatEquation normalizer_pos) p (show 0 < 2*b by positivity) y
      have hPa := (checked_envelope_donor% HeatEquation prefactor_anti) (E:=E) ha hau
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hN.le) (sq_nonneg _)
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha hau) hPa hp.le (by positivity)
    _ = ((4/a)*(prefactor E a/prefactor E (2*b))*‖e‖^2)*density p (2*b) y := by
      unfold density
      field_simp [hpB.ne']

end
end ColdStartV13.HeatFisherEnvelopeAtoms
