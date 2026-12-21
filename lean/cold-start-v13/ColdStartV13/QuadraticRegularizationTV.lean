import ColdStartV13.MoreauPartitionTV
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Quadratic regularization cost for the rounded Gibbs law

V13 Proposition (condition), the step from H to V before Moreau
smoothing. Convexity under positive scaling bounds the energy moments
without requiring differentiability of H. Gaussian regularization then
costs at most the expected added energy in event total variation.
-/

namespace ColdStartV13.QuadraticRegularizationTV

open MeasureTheory Filter Set Metric
open GibbsCurvature MoreauPartitionTV
open scoped Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scale_energy_le {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : E) : H (t • x) ≤ t*H x := by
  have hh := hH.2 (Set.mem_univ x) (Set.mem_univ (0:E)) ht (sub_nonneg.mpr ht')
    (show t+(1-t)=1 by ring)
  simpa only [smul_zero, add_zero, h₀, smul_eq_mul, mul_zero] using hh

/-- Integrability at every inverse temperature follows from convex
scaling and a finite partition at one inverse temperature. -/
theorem exp_scale_integrable {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E))
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => Real.exp (-t * H x)) (volume : Measure E) := by
  have hm : AEStronglyMeasurable (fun x => Real.exp (-t * H x)) (volume : Measure E) := by
    exact (continuous_const.mul hc).rexp.aestronglyMeasurable
  by_cases ht' : t ≤ 1
  · have hi := (integrable_comp_smul_iff (volume : Measure E)
      (fun x => Real.exp (-H x)) ht.ne').2 hZ
    refine hi.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    simpa only [neg_mul] using neg_le_neg (scale_energy_le hH h₀ ht.le ht' x)
  · refine hZ.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (lt_of_not_ge ht').le (hn x)

def energyTest (a b u : ℝ) : ℝ := (a+b*u)*Real.exp (-u)

private theorem energyTest_deriv (a b t h : ℝ) :
    HasDerivAt (fun s => energyTest a b (s*h))
      (-h*((a-b)+b*t*h)*Real.exp (-t*h)) t := by
  have ht := (hasDerivAt_id' t).mul_const h
  convert (((ht.const_mul b).const_add a).mul (ht.neg.exp)) using 1
  · rfl
  · simp only [Pi.neg_apply, neg_mul]
    ring

private theorem energyTest_antitone {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    AntitoneOn (energyTest a b) (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (by unfold energyTest; fun_prop)
    (f' := fun u => -1*((a-b)+b*u*1)*Real.exp (-u*1))
  · intro t _
    simpa only [mul_one] using (energyTest_deriv a b t 1).hasDerivWithinAt
  · intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    have hq : 0 ≤ (a-b)+b*u*1 := add_nonneg (sub_nonneg.mpr hba) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hq)
      (Real.exp_nonneg _)

private theorem energyTest_integrable {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E))
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Integrable (fun x => energyTest a b (t*H x)) (volume : Measure E) := by
  have hZ' := exp_scale_integrable hH h₀ hn hc hZ (show 0 < t/2 by positivity)
  refine (hZ'.const_mul (a+2*b)).mono' (by unfold energyTest; fun_prop)
    (Eventually.of_forall fun x => ?_)
  have hh : 0 ≤ H x := hn x
  have hp : 0 ≤ t*H x/2 := by positivity
  have h1 : 1 ≤ Real.exp (t*H x/2) := Real.one_le_exp hp
  have h2 : t*H x ≤ 2*Real.exp (t*H x/2) := by linarith [Real.add_one_le_exp (t*H x/2)]
  have hs : a+b*(t*H x) ≤ (a+2*b)*Real.exp (t*H x/2) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  rw [Real.norm_of_nonneg (show 0 ≤ energyTest a b (t*H x) by unfold energyTest; positivity)]
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Convex dilation of a positive Gibbs density yields the weighted
energy inequality used for both exact moments. -/
theorem energy_scaling_inequality {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E))
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Integrable (fun x => H x*((a-b)+b*H x)*Real.exp (-H x)) (volume : Measure E) ∧
    (∫ x, H x*((a-b)+b*H x)*Real.exp (-H x)) ≤
      (Module.finrank ℝ E : ℝ) * ∫ x, energyTest a b (H x) := by
  let d := Module.finrank ℝ E
  have ha : 0 ≤ a := hb.trans hba
  let F := fun t => fun x : E => energyTest a b (t*H x)
  let F' := fun t => fun x : E => -H x*((a-b)+b*t*H x)*Real.exp (-t*H x)
  have hFi (t : ℝ) (ht : 0 < t) : Integrable (F t) (volume : Measure E) :=
    energyTest_integrable hH h₀ hn hc hZ ha hb ht
  have hFd (t : ℝ) (x : E) : HasDerivAt (fun s => F s x) (F' t x) t :=
    energyTest_deriv a b t (H x)
  let B := fun x : E => (4*a+64*b)*Real.exp (-(1/4:ℝ)*H x)
  have hBi : Integrable B (volume : Measure E) :=
    (exp_scale_integrable hH h₀ hn hc hZ (by norm_num : (0:ℝ) < 1/4)).const_mul _
  have hB (x : E) (t : ℝ) (ht : t ∈ Ioo (1/2 : ℝ) 2) : ‖F' t x‖ ≤ B x := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    let h := H x
    have hh : 0 ≤ h := hn x
    have he : 1+h/4+(h/4)^2/2 ≤ Real.exp (h/4) := Real.quadratic_le_exp_of_nonneg (by positivity)
    have hh1 : h ≤ 4*Real.exp (h/4) := by
      nlinarith only [he, sq_nonneg h]
    have hh2 : h^2 ≤ 32*Real.exp (h/4) := by
      nlinarith only [he, hh]
    have htB : b*t ≤ b*2 := mul_le_mul_of_nonneg_left ht.2.le hb
    have hpoly : h*((a-b)+b*t*h) ≤ (4*a+64*b)*Real.exp (h/4) := by
      nlinarith only [mul_le_mul_of_nonneg_left hh1 ha, mul_le_mul_of_nonneg_left hh2 hb,
        mul_nonneg hb hh, mul_le_mul_of_nonneg_right htB (sq_nonneg h)]
    have hexp : Real.exp (-t*h) ≤ Real.exp (-h/2) := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right ht.1.le hh])
    have hpolyn : 0 ≤ h*((a-b)+b*t*h) := by positivity
    change ‖-h*((a-b)+b*t*h)*Real.exp (-t*h)‖ ≤ (4*a+64*b)*Real.exp (-(1/4:ℝ)*h)
    rw [show -h*((a-b)+b*t*h)*Real.exp (-t*h) =
        -(h*((a-b)+b*t*h)*Real.exp (-t*h)) by ring, norm_neg,
      Real.norm_of_nonneg (mul_nonneg hpolyn (Real.exp_nonneg _))]
    refine (mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hS : Ioo (1/2 : ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := F) (F' := F') (bound := B) hS
    (Eventually.of_forall (fun _ => by unfold F energyTest; fun_prop))
    (hFi 1 one_pos) (by unfold F'; fun_prop)
    (Eventually.of_forall hB) hBi (Eventually.of_forall fun x t _ => hFd t x)
  let A := fun t : ℝ => t^d * ∫ x, F t x
  have hA : HasDerivAt A ((d:ℝ)*(∫ x, F 1 x) + ∫ x, F' 1 x) 1 := by
    have hp : HasDerivAt (fun t : ℝ => t^d) (d:ℝ) 1 := by
      simpa only [one_pow, mul_one] using hasDerivAt_pow d (1:ℝ)
    simpa only [A, one_pow, one_mul] using hp.fun_mul hD.2
  have hmax (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : A t ≤ A 1 := by
    have htest (x : E) : energyTest a b (t*H x) ≤ energyTest a b (H (t • x)) :=
      energyTest_antitone hb hba (hn _) (mul_nonneg ht.le (hn x)) (scale_energy_le hH h₀ ht.le ht' x)
    have hfi := hFi 1 one_pos
    simp only [F, one_mul] at hfi
    have hfi' := (integrable_comp_smul_iff (volume : Measure E)
      (fun x => energyTest a b (H x)) ht.ne').2 hfi
    have hmono := mul_le_mul_of_nonneg_left (integral_mono (hFi t ht) hfi' htest)
      (pow_nonneg ht.le d)
    have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun x => energyTest a b (H x)) t (hR := ht.le)
    dsimp only [F] at hmono
    rw [he, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_mul] at hmono
    simpa only [A, F, one_pow, one_mul] using hmono
  have hleft : Tendsto (fun t : ℝ => slope A 1 t) (𝓝[<] (1:ℝ))
      (𝓝 ((d:ℝ)*(∫ x, F 1 x) + ∫ x, F' 1 x)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hA)).mono_left (nhdsWithin_mono _ ?_)
    intro x hx
    exact ne_of_lt hx
  have hslope : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 ≤ slope A 1 t := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax t ht.1 ht.2.le))
      (sub_nonpos.mpr ht.2.le)
  have hfneg : F' 1 = fun x => -(H x*((a-b)+b*H x)*Real.exp (-H x)) := by
    funext x
    dsimp only [F']
    simp only [mul_one, neg_mul, one_mul]
  have hsign := ge_of_tendsto hleft hslope
  rw [hfneg, integral_neg] at hsign
  have hint := hD.1
  rw [hfneg] at hint
  refine ⟨by simpa only [neg_neg] using hint.fun_neg, ?_⟩
  simpa only [F, one_mul] using sub_nonneg.mp (show 0 ≤ _ - _ from hsign)


/-- Exact first and second energy moments of the normalized rounded
Gibbs measure. This proves the inequalities in the manuscript's
regularization paragraph without needing the intermediate score IBP. -/
theorem gibbs_energy_moments {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E)) :
    let d : ℝ := Module.finrank ℝ E
    Integrable H (gibbs H) ∧ Integrable (fun x => H x^2) (gibbs H) ∧
    (∫ x, H x ∂(gibbs H)) ≤ d ∧ (∫ x, H x^2 ∂(gibbs H)) ≤ d*(d+1) := by
  intro d
  have h1 := energy_scaling_inequality hH h₀ hn hc hZ (a := 1) (b := 0) le_rfl zero_le_one
  have h2 := energy_scaling_inequality hH h₀ hn hc hZ (a := 1) (b := 1) zero_le_one le_rfl
  simp only [energyTest, sub_zero, zero_mul, add_zero, mul_one, one_mul] at h1
  simp only [energyTest, sub_self, one_mul, zero_add, ← pow_two] at h2
  have hH1 : Integrable H (gibbs H) := (integrable_tilted_iff hZ H).mpr
    (by simpa only [smul_eq_mul, mul_comm] using h1.1)
  have hH2 : Integrable (fun x => H x^2) (gibbs H) :=
    (integrable_tilted_iff hZ _).mpr (by simpa only [smul_eq_mul, mul_comm] using h2.1)
  have hN (g : E → ℝ) :
      (∫ x, g x ∂(gibbs H)) = (∫ x, g x * Real.exp (-H x))/partition H := by
    rw [gibbs, integral_tilted, ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (Real.exp (-H x)/partition H)*g x = g x*Real.exp (-H x)/partition H
      ring
  have hzp : 0 < partition H := integral_exp_pos hZ
  have he1 : (∫ x, H x ∂(gibbs H)) ≤ d := by
    rw [hN]
    exact (div_le_iff₀ hzp).mpr h1.2
  refine ⟨hH1, hH2, he1, ?_⟩
  have hsplit : (∫ x, (1+H x)*Real.exp (-H x)) =
      partition H + ∫ x, H x*Real.exp (-H x) := by
    simp_rw [add_mul, one_mul]
    exact integral_add hZ h1.1
  have h2' := h2.2
  rw [hsplit] at h2'
  rw [hN]
  refine (div_le_iff₀ hzp).mpr ?_
  have h1' : (∫ x, H x*Real.exp (-H x)) ≤ d*partition H := h1.2
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h1' (partition H))
    (show 0 ≤ d by dsimp only [d]; positivity)
  change (∫ x, H x^2 * Real.exp (-H x)) ≤ d*(d+1)*partition H
  nlinarith only [h2', h3]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded sublevel yields the exact pointwise radius in Proposition
(condition). The factor 1+H/c arises by scaling to c/(c+H). -/
theorem rounded_radius {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) {c R : ℝ} (hc : 0 < c)
    (hout : ∀ x, H x ≤ c → ‖x‖ ≤ R) (x : E) :
    ‖x‖ ≤ R*(1+H x/c) := by
  let t := c/(c+H x)
  have hq : 0 < c+H x := add_pos_of_pos_of_nonneg hc (hn x)
  have ht : 0 < t := div_pos hc hq
  have ht' : t ≤ 1 := (div_le_one hq).mpr (le_add_of_nonneg_right (hn x))
  have hbound : t*H x ≤ c := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith only [sq_nonneg c]
  have hh := hout (t • x) ((scale_energy_le hH h₀ ht.le ht' x).trans hbound)
  rw [norm_smul, Real.norm_of_nonneg ht.le] at hh
  have he : t*(R*(1+H x/c)) = R := by
    dsimp only [t]
    field_simp [hc.ne', hq.ne']
  rw [← he] at hh
  exact le_of_mul_le_mul_left hh ht

theorem gibbs_radius_second_moment {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E))
    (hd : 1 ≤ Module.finrank ℝ E) {R : ℝ}
    (hout : ∀ x, H x ≤ (Module.finrank ℝ E : ℝ) → ‖x‖ ≤ R) :
    let d : ℝ := Module.finrank ℝ E
    Integrable (fun x => ‖x‖^2) (gibbs H) ∧
    (∫ x, ‖x‖^2 ∂(gibbs H)) ≤ R^2*(4+d⁻¹) := by
  intro d
  have hμ : IsProbabilityMeasure (gibbs H) := gibbs_probability hZ
  have hd₁ : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast hd
  have hd₀ : 0 < d := zero_lt_one.trans_le hd₁
  let k := d⁻¹
  have hk : 0 ≤ k := inv_nonneg.mpr hd₀.le
  let B := fun x => R^2*(1+(2*k)*H x+k^2*H x^2)
  obtain ⟨hI1,hI2,hE1,hE2⟩ := gibbs_energy_moments hH h₀ hn hc hZ
  have hB : Integrable B (gibbs H) :=
    (((integrable_const (1:ℝ)).add (hI1.const_mul (2*k))).add (hI2.const_mul (k^2))).const_mul (R^2)
  have hpt (x : E) : ‖x‖^2 ≤ B x := by
    have hnorm := rounded_radius hH h₀ hn hd₀ hout x
    refine (pow_le_pow_left₀ (norm_nonneg x) hnorm 2).trans_eq ?_
    simp only [B, k, div_eq_mul_inv]
    ring
  have hrI : Integrable (fun x => ‖x‖^2) (gibbs H) := by
    refine hB.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖x‖)] using hpt x
  refine ⟨hrI, (integral_mono hrI hB hpt).trans ?_⟩
  simp only [B, integral_const_mul]
  have h11 : Integrable (fun _ : E => (1:ℝ)) (gibbs H) := integrable_const _
  have h12 : Integrable (fun x => (2*k)*H x) (gibbs H) := hI1.const_mul _
  have h13 : Integrable (fun x => k^2*H x^2) (gibbs H) := hI2.const_mul _
  have hI12 : Integrable (fun x => 1+(2*k)*H x) (gibbs H) := h11.add h12
  rw [integral_add hI12 h13, integral_add h11 h12, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  have hK1 : (2*k)*d = 2 := by dsimp only [k]; field_simp [hd₀.ne']
  have hK2 : k^2*(d*(d+1)) = 1+k := by dsimp only [k]; field_simp [hd₀.ne']
  change 1 + (2*k)*(∫ x, H x ∂(gibbs H)) + k^2*(∫ x, H x^2 ∂(gibbs H)) ≤ 4+k
  have hh1 := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ 2*k by positivity)
  have hh2 := mul_le_mul_of_nonneg_left hE2 (sq_nonneg k)
  rw [hK1] at hh1
  rw [hK2] at hh2
  linarith only [hh1, hh2]

/-- Actual H→V cost in Proposition (condition), with explicit
constant 5/2 and no regularity or moment premise beyond the convex
rounded potential and its finite partition. -/
theorem v13_quadratic_regularization_tv {H : E → ℝ} (hH : ConvexOn ℝ univ H) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hZ : Integrable (fun x => Real.exp (-H x)) (volume : Measure E))
    (hd : 1 ≤ Module.finrank ℝ E) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hout : ∀ x, H x ≤ (Module.finrank ℝ E : ℝ) → ‖x‖ ≤ R) :
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    Integrable (fun x => Real.exp (-V x)) (volume : Measure E) ∧
    TVTransfer.eventTV (gibbs H) (gibbs V) ≤ (5/2)*δ := by
  intro V
  let d : ℝ := Module.finrank ℝ E
  have hd₁ : 1 ≤ d := by dsimp only [d]; exact_mod_cast hd
  have hdi : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd₁
  let s := δ/R^2
  let q : E → ℝ := fun x => s*‖x‖^2/2
  have hs : 0 ≤ s := div_nonneg hδ (sq_nonneg R)
  have hq (x : E) : 0 ≤ q x := by unfold q; positivity
  have hHle (x : E) : H x ≤ V x := le_add_of_nonneg_right (hq x)
  have hμ : IsProbabilityMeasure (gibbs H) := gibbs_probability hZ
  have hVC : Continuous V := by dsimp only [V]; fun_prop
  have hVZ : Integrable (fun x => Real.exp (-V x)) (volume : Measure E) :=
    hZ.mono' hVC.neg.rexp.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (hHle x)))
  have ⟨hI,hB⟩ := gibbs_radius_second_moment hH h₀ hn hc hZ hd hout
  have hqI : Integrable q (gibbs H) := (hI.const_mul s).div_const 2
  have hqB : (∫ x, q x ∂(gibbs H)) ≤ (5/2)*δ := by
    simp only [q, integral_div, integral_const_mul]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have h5 := hB.trans (mul_le_mul_of_nonneg_left
      (show 4+d⁻¹ ≤ 5 by linarith only [hdi]) (sq_nonneg R))
    refine (mul_le_mul_of_nonneg_left h5 hs).trans_eq ?_
    dsimp only [s]
    field_simp [hR.ne']
  have hqe : Integrable (fun x => Real.exp (-q x)) (gibbs H) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold q; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq x))
  have hratio : (∫ x, Real.exp (-q x) ∂(gibbs H)) = partition V/partition H := by
    have hfun : (fun x => -H x) + (fun x => -q x) = fun x => -V x := by
      funext x
      change -H x - q x = -(H x+q x)
      ring
    rw [gibbs, integral_exp_tilted, hfun]
    rfl
  have hmono : (∫ x, 1-q x ∂(gibbs H)) ≤ ∫ x, Real.exp (-q x) ∂(gibbs H) :=
    integral_mono ((integrable_const (1:ℝ)).sub hqI) hqe
    (fun x => show 1-q x ≤ Real.exp (-q x) by linarith [Real.add_one_le_exp (-q x)])
  rw [integral_sub (integrable_const _) hqI, integral_const, probReal_univ, one_smul,
    hratio] at hmono
  have ht := eventTV_gibbs_of_pointwise hVZ hZ hHle
  have hsym : TVTransfer.eventTV (gibbs H) (gibbs V) =
      TVTransfer.eventTV (gibbs V) (gibbs H) := by
    unfold TVTransfer.eventTV
    simp only [abs_sub_comm]
  rw [hsym]
  exact ⟨hVZ, ht.trans (by linarith only [hmono, hqB])⟩

/-- A positive strong-convexity modulus for the rounded potential
discharges the partition premise, as in Proposition (condition). -/
theorem v13_quadratic_regularization_tv_of_strongConvex {H : E → ℝ} {m : ℝ}
    (hH : StrongConvexOn univ m H) (hm : 0 < m) (h₀ : H 0 = 0)
    (hn : ∀ x, 0 ≤ H x) (hc : Continuous H)
    (hd : 1 ≤ Module.finrank ℝ E) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hout : ∀ x, H x ≤ (Module.finrank ℝ E : ℝ) → ‖x‖ ≤ R) :
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    Integrable (fun x => Real.exp (-V x)) (volume : Measure E) ∧
    TVTransfer.eventTV (gibbs H) (gibbs V) ≤ (5/2)*δ := by
  have hmode (x : E) : H 0 ≤ H x := h₀.symm ▸ hn x
  have hZ := gibbs_integrable_of_mode hm hH hc 0 hmode
  exact v13_quadratic_regularization_tv (strongConvexOn_zero.mp (hH.mono hm.le))
    h₀ hn hc hZ hd hR hδ hout

end
end ColdStartV13.QuadraticRegularizationTV
