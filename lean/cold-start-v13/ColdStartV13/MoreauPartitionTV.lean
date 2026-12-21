import ColdStartV13.MoreauFallback
import ColdStartV13.GibbsCurvature
import ColdStartV13.TVTransfer
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Partition and total variation cost of the unit Moreau envelope

V13, Proposition (condition), radial smoothing step. The radius law is
the actual Rayleigh law (not a free tail premise), and the convex
sublevel interpolation uses only a single inner ball, nonnegativity,
and the exact proximal minimizer.
-/

namespace ColdStartV13.MoreauPartitionTV

open MeasureTheory ProbabilityTheory Filter Set Metric Real
open GibbsCurvature
open scoped NNReal ENNReal Topology

noncomputable section

def radial (q t : ℝ) : ℝ := t * Real.exp (-q * t^2/2)

private theorem radial_primitive {q : ℝ} (hq : 0 < q) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -q⁻¹ * Real.exp (-q * x^2 / 2)) (radial q t) t := by
  have he := (((hasDerivAt_id' t).pow 2).const_mul (-q)).div_const 2
  convert (he.exp.const_mul (-q⁻¹)) using 1
  simp only [radial, Pi.pow_apply]
  field_simp [hq.ne']
  ring

private theorem radial_primitive_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ => -q⁻¹ * Real.exp (-q * t^2 / 2)) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have ht := (hp.const_mul_atTop_of_neg (neg_lt_zero.mpr hq)).atBot_div_const (by norm_num : (0:ℝ) < 2)
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (-q⁻¹)

theorem radial_integrableOn {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) :
    IntegrableOn (radial q) (Ioi u) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => radial_primitive hq t)
    (fun _t ht => mul_nonneg (hu.trans ht.le) (Real.exp_nonneg _)) (radial_primitive_tendsto hq)

theorem radial_integral {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) :
    (∫ t in Ioi u, radial q t) = Real.exp (-q*u^2/2)/q := by
  have ht := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => radial_primitive hq t)
    (fun t (ht : t ∈ Ioi u) => mul_nonneg (hu.trans ht.le) (Real.exp_nonneg _))
    (radial_primitive_tendsto hq)
  convert ht using 1
  ring

/-- Probability density t exp(-t²/2) on the positive half-line. -/
def rayleigh : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (radial 1 t))

theorem rayleigh_survival {u : ℝ} (hu : 0 ≤ u) :
    rayleigh (Ioi u) = ENNReal.ofReal (Real.exp (-u^2/2)) := by
  rw [rayleigh, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hu)]
  have hi := radial_integrableOn (q := 1) one_pos hu
  have hn : ∀ᵐ t ∂(volume.restrict (Ioi u)), 0 ≤ radial 1 t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (hu.trans ht.le) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, radial_integral one_pos hu]
  simp

theorem rayleigh_Iic_zero : rayleigh (Iic 0) = 0 := by
  rw [rayleigh, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, show Iic (0:ℝ) ∩ Ioi 0 = ∅ by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun h => not_lt_of_ge h.1 h.2]
  simp

theorem rayleigh_probability : IsProbabilityMeasure rayleigh := by
  refine ⟨?_⟩
  have h := measure_add_measure_compl (μ := rayleigh) (s := Ioi (0 : ℝ)) measurableSet_Ioi
  rw [rayleigh_survival le_rfl, compl_Ioi, rayleigh_Iic_zero, add_zero] at h
  norm_num at h
  exact h.symm

theorem rayleigh_ae_pos : ∀ᵐ t ∂rayleigh, 0 < t := by
  rw [ae_iff]
  rw [show {t : ℝ | ¬ 0 < t} = Iic 0 by ext t; exact not_lt]
  exact rayleigh_Iic_zero

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a permitted displacement h the inner-ball point z+h/λ
cancels h in the convex combination. This is the pointwise estimate
used before integrating the Rayleigh tail. -/
theorem radial_interpolation {V : E → ℝ} (hV : ConvexOn ℝ univ V) (hn : ∀ v, 0 ≤ V v)
    (x h z : E) {r t c : ℝ} (hr : 0 < r) (ht : 0 < t) (hh : ‖h‖ ≤ t)
    (hb : ∀ v, ‖v-z‖ ≤ r → V v ≤ c) :
    let l := t/r
    V ((1+l)⁻¹ • (x+l • z)) ≤ V (x-h) + l*c := by
  intro ℓ
  have hℓ : 0 < ℓ := div_pos ht hr
  have hden : 0 < 1+ℓ := by positivity
  let y := z + ℓ⁻¹ • h
  have hy : ‖y-z‖ ≤ r := by
    change ‖z + ℓ⁻¹ • h - z‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hℓ.le),
      ← div_eq_inv_mul, div_le_iff₀ hℓ]
    have he : r * ℓ = t := by dsimp only [ℓ]; field_simp
    rwa [he]
  have hc := hV.2 (Set.mem_univ (x-h)) (Set.mem_univ y)
    (show 0 ≤ (1+ℓ)⁻¹ by positivity) (show 0 ≤ ℓ*(1+ℓ)⁻¹ by positivity) (by field_simp)
  have hcomb : (1+ℓ)⁻¹ • (x-h) + (ℓ*(1+ℓ)⁻¹) • y =
      (1+ℓ)⁻¹ • (x+ℓ • z) := by
    dsimp only [y]
    rw [smul_add, smul_smul, smul_add, smul_sub]
    have he : (ℓ*(1+ℓ)⁻¹)*ℓ⁻¹ = (1+ℓ)⁻¹ := by field_simp
    rw [he]
    module
  rw [hcomb] at hc
  simp only [smul_eq_mul] at hc
  have hcoef : 0 ≤ ℓ*(1+ℓ)⁻¹ := by positivity
  have hpos := add_le_add_right (mul_le_mul_of_nonneg_left (hb y hy) hcoef)
    ((1+ℓ)⁻¹ * V (x-h))
  have hmul := mul_le_mul_of_nonneg_left (hc.trans hpos) hden.le
  rw [show (1+ℓ)*((1+ℓ)⁻¹ * V (x-h) + (ℓ*(1+ℓ)⁻¹) * c) = V (x-h)+ℓ*c by
    field_simp] at hmul
  nlinarith only [hmul, mul_nonneg hℓ.le (hn ((1+ℓ)⁻¹ • (x+ℓ • z)))]

end Geometry


/-- Explicit linear bound for the Rayleigh moment needed by the manuscript. -/
theorem rayleigh_mgf_bound {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1/6) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (3*δ*t)) ∂rayleigh) ≤ ENNReal.ofReal (1+18*δ) := by
  let q := 1-3*δ
  have hq : 0 < q := by dsimp [q]; linarith
  have hρ : Measurable (fun t => ENNReal.ofReal (radial 1 t)) := by unfold radial; fun_prop
  have he : Measurable (fun t => ENNReal.ofReal (Real.exp (3*δ*t))) := by fun_prop
  rw [rayleigh, lintegral_withDensity_eq_lintegral_mul _ hρ he]
  have hmono :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (radial 1 t) * ENNReal.ofReal (Real.exp (3*δ*t))) ≤
        ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (3*δ/2)) * ENNReal.ofReal (radial q t) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have htn : 0 ≤ t := ht.le
    rw [← ENNReal.ofReal_mul (show 0 ≤ radial 1 t from mul_nonneg htn (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [radial]
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) htn
    dsimp only [q]
    nlinarith only [sq_nonneg (t-1), mul_nonneg hδ (sq_nonneg (t-1))]
  refine hmono.trans ?_
  rw [lintegral_const_mul _ (by unfold radial; fun_prop)]
  have h0 : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ radial q t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (radial_integrableOn hq le_rfl) h0,
    radial_integral hq le_rfl, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_div, Real.exp_zero]
  apply ENNReal.ofReal_le_ofReal
  have hq₁ : 0 < 1-3*δ/2 := by linarith
  have ht : Real.exp (3*δ/2) ≤ 1/(1-3*δ/2) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  rw [show Real.exp (3*δ/2)*(1/q) = Real.exp (3*δ/2)/q by ring]
  refine (div_le_div_of_nonneg_right ht hq.le).trans ?_
  rw [show 1/(1-3*δ/2)/q = 1/((1-3*δ/2)*q) by field_simp,
    div_le_iff₀ (mul_pos hq₁ hq)]
  have hq₂ : (1-3*δ/2)*q ≥ 1/4 := by
    dsimp only [q]
    nlinarith [sq_nonneg δ]
  have hq₃ : (1-3*δ/2)*q ≥ 1-9*δ/2 := by
    dsimp only [q]
    nlinarith [sq_nonneg δ]
  nlinarith only [hq₃, mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ 18*δ by positivity)]

section Partition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_affine (f : E → ℝ≥0∞) (hf : Measurable f)
    (b : E) {c : ℝ} (hc : 0 < c) :
    (∫⁻ x, f (c⁻¹ • (x+b))) = ENNReal.ofReal (c^Module.finrank ℝ E) * ∫⁻ x, f x := by
  let g : E → ℝ≥0∞ := fun x => f (c⁻¹ • x)
  change (∫⁻ x, g (x+b)) = _
  rw [lintegral_add_right_eq_self (μ := (volume : Measure E)) g b]
  unfold g
  rw [← lintegral_map hf (continuous_const_smul c⁻¹).measurable,
    Measure.map_addHaar_smul (volume : Measure E) (inv_ne_zero hc.ne'), lintegral_smul_measure,
    inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hc.le _)]
  rfl

/-- One-sided partition comparison transfers to event TV with no
factor of two: the larger density contains a common submeasure. -/
theorem eventTV_gibbs_of_pointwise {V W : E → ℝ}
    (hV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hWV : ∀ x, W x ≤ V x) :
    TVTransfer.eventTV (gibbs V) (gibbs W) ≤ 1-partition V/partition W := by
  let P := gibbs V
  let Q := gibbs W
  let Z := partition V
  let Z' := partition W
  have hP : IsProbabilityMeasure P := gibbs_probability hV
  have hQ : IsProbabilityMeasure Q := gibbs_probability hW
  have hZ : 0 < Z := integral_exp_pos hV
  have hZ' : 0 < Z' := integral_exp_pos hW
  have hpoint (x : E) : Real.exp (-V x) ≤ Real.exp (-W x) :=
    Real.exp_le_exp.mpr (neg_le_neg (hWV x))
  have hZle : Z ≤ Z' := integral_mono hV hW hpoint
  have hm (F : E → ℝ) (s : Set E) (hs : MeasurableSet s) :
      (gibbs F).real s = (∫ x in s, Real.exp (-F x))/partition F := by
    have hn : 0 ≤ (∫ x in s, Real.exp (-F x))/(∫ x, Real.exp (-F x)) :=
      div_nonneg (integral_nonneg fun x => Real.exp_nonneg _)
        (integral_nonneg fun x => Real.exp_nonneg _)
    rw [gibbs, Measure.real, tilted_apply_eq_ofReal_integral' _ hs, integral_div,
      ENNReal.toReal_ofReal hn]
    rfl
  have hdom (s : Set E) (hs : MeasurableSet s) : (Z/Z') * P.real s ≤ Q.real s := by
    change (Z/Z') * (gibbs V).real s ≤ (gibbs W).real s
    rw [hm V s hs, hm W s hs]
    have hcancel (T : ℝ) : (Z/Z')*(T/Z) = T/Z' := by field_simp
    rw [hcancel]
    exact div_le_div_of_nonneg_right (integral_mono hV.integrableOn hW.integrableOn hpoint) hZ'.le
  have hθ : 0 ≤ 1-Z/Z' := sub_nonneg.mpr ((div_le_one hZ').mpr hZle)
  have hup (s : Set E) (hs : MeasurableSet s) : P.real s-Q.real s ≤ 1-Z/Z' := by
    have hi := hdom s hs
    have hA : P.real s ≤ 1 := measureReal_le_one
    nlinarith only [hi, mul_nonneg hθ (sub_nonneg.mpr hA)]
  apply TVTransfer.eventTV_le_of_eventDiff_le
  intro s hs
  change |P.real s-Q.real s| ≤ 1-Z/Z'
  refine abs_le.mpr ⟨?_, hup s hs⟩
  have hu := hup sᶜ hs.compl
  rw [measureReal_compl hs, measureReal_compl hs, probReal_univ, probReal_univ] at hu
  linarith only [hu]


/-- Tonelli and the exact Haar scaling in the manuscript's radial estimate.
No regularity of the proximal point map is needed for this inequality. -/
theorem moreau_lintegral_le {V : E → ℝ} (hV : ConvexOn ℝ univ V) (hcV : Continuous V)
    (hn : ∀ x, 0 ≤ V x) (p : E → E) (z : E) {r δ : ℝ} (hr : 0 < r)
    (hslope : (2*(Module.finrank ℝ E : ℝ)+1)/r ≤ 3*δ)
    (hb : ∀ v, ‖v-z‖ ≤ r → V v ≤ (Module.finrank ℝ E : ℝ)+1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-MoreauCurvature.envelope V p x))) ≤
      (∫⁻ t, ENNReal.ofReal (Real.exp (3*δ*t)) ∂rayleigh) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) := by
  have hν : IsProbabilityMeasure rayleigh := rayleigh_probability
  let d := Module.finrank ℝ E
  let f : E → ℝ → ℝ≥0∞ := fun x t => ENNReal.ofReal
    (Real.exp ((t/r)*(d+1) - V ((1+t/r)⁻¹ • (x+(t/r) • z))))
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  have hx (x : E) :
      ENNReal.ofReal (Real.exp (-MoreauCurvature.envelope V p x)) ≤ (∫⁻ t, f x t ∂rayleigh) := by
    let h := x-p x
    let J := Ioi ‖h‖
    have hJ : MeasurableSet J := measurableSet_Ioi
    have hA : (∫⁻ t, J.indicator (fun _ => ENNReal.ofReal (Real.exp (-V (p x)))) t ∂rayleigh) =
        ENNReal.ofReal (Real.exp (-MoreauCurvature.envelope V p x)) := by
      rw [lintegral_indicator_const hJ, rayleigh_survival (norm_nonneg h),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [MoreauCurvature.envelope, MoreauCurvature.objective, h,
        norm_sub_rev x (p x)]
      congr 2
      ring
    rw [← hA]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ J
    · have hlt : ‖h‖ < t := ht
      have hpos := lt_of_le_of_lt (norm_nonneg h) hlt
      have hgeom := radial_interpolation hV hn x h z hr hpos hlt.le hb
      dsimp only [h] at hgeom
      rw [sub_sub_cancel] at hgeom
      rw [Set.indicator_of_mem ht]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith only [hgeom]
    · simp [Set.indicator_of_notMem ht]
  have ht (t : ℝ) (htpos : 0 < t) :
      (∫⁻ x, f x t) ≤ ENNReal.ofReal (Real.exp (3*δ*t)) *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) := by
    let l := t/r
    have hl : 0 ≤ l := (div_pos htpos hr).le
    have h1 : 0 < 1+l := by positivity
    let F : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-V x))
    have hF : Measurable F := hcV.neg.rexp.measurable.ennreal_ofReal
    have hfe : (fun x => f x t) =
        fun x => ENNReal.ofReal (Real.exp (l*(d+1))) * F ((1+l)⁻¹ • (x+l • z)) := by
      funext x
      have h := Real.exp_add (l*(d+1)) (-V ((1+l)⁻¹ • (x+l • z)))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← h]
      rfl
    have hFa : Measurable (fun x : E => F ((1+l)⁻¹ • (x+l • z))) := by
      exact hF.comp (show Measurable (fun x : E => (1+l)⁻¹ • (x+l • z)) by fun_prop)
    rw [hfe, lintegral_const_mul _ hFa,
      lintegral_affine F hF (l • z) h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hp : (1+l)^d ≤ Real.exp ((d:ℝ)*l) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ h1.le (Real.add_one_le_exp l |>.trans_eq' (add_comm l 1)) d
    have hcoef : l*((d:ℝ)+1) + (d:ℝ)*l ≤ 3*δ*t := by
      have hs := mul_le_mul_of_nonneg_right hslope htpos.le
      convert hs using 1
      dsimp only [l]
      ring
    exact (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hcoef)
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, f x t ∂rayleigh := lintegral_mono hx
    _ = ∫⁻ t, (∫⁻ x, f x t) ∂rayleigh := lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (3*δ*t)) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) ∂rayleigh :=
        lintegral_mono_ae (rayleigh_ae_pos.mono ht)
    _ = _ := lintegral_mul_const _ (by fun_prop)

open ConvexAnalysis

/-- Exact finite partition ratio and TV conclusion for the actual unit
Moreau potential in Proposition (condition). Here r=d/δ and the
pointwise inner-ball bound d+1 is weaker than the manuscript's
d+δ/2, so no rounding theorem is needed for this local statement. -/
theorem v13_moreau_partition_tv {V : E → ℝ} (hV : ConvexOn ℝ univ V) (hc : Continuous V)
    (hn : ∀ x, 0 ≤ V x)
    (hZ : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hd : 1 ≤ Module.finrank ℝ E) (z : E) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6)
    (hb : ∀ v, ‖v-z‖ ≤ (Module.finrank ℝ E : ℝ)/δ → V v ≤ (Module.finrank ℝ E : ℝ)+1) :
    let W := fun y => (moreauEnvelope 1 (fun x => (V x : EReal)) y).toReal
    Integrable (fun x => Real.exp (-W x)) (volume : Measure E) ∧
    (partition W / partition V ≤ ∫ t, Real.exp (3*δ*t) ∂rayleigh) ∧
    (∫ t, Real.exp (3*δ*t) ∂rayleigh) ≤ 1+18*δ ∧
    TVTransfer.eventTV (gibbs V) (gibbs W) ≤ 18*δ := by
  intro W
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d : ℝ := Module.finrank ℝ E
  have hd' : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast hd
  let f : E → EReal := fun x => (V x : EReal)
  let p := prox f
  let r := d/δ
  have hr : 0 < r := div_pos (zero_lt_one.trans_le hd') hδ
  have hf : ConvexFun f := convexFun_coe_iff.mpr hV
  have hl : LowerSemicontinuous f := (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hp : IsProper f := ⟨fun x => EReal.bot_lt_coe _, ⟨0, EReal.coe_lt_top _⟩⟩
  have he : W = MoreauCurvature.envelope V p := by
    funext y
    simpa [f, p, W, MoreauCurvature.envelope, MoreauCurvature.objective] using
      hf.toReal_moreauEnvelope hl hp (by norm_num : (0:ℝ) < 1) y
  have hWV (x : E) : W x ≤ V x := by
    rw [he]
    have hx := MoreauFallback.unit_prox_minimizes V hV hc x x
    simpa [MoreauCurvature.envelope, MoreauCurvature.objective, p, f] using hx
  have hCW : Continuous W := continuous_iff_continuousAt.mpr fun x =>
    (MoreauFallback.unit_moreau_finite V hV hc x).hasFDerivAt.continuousAt
  have hsl : (2*d+1)/r ≤ 3*δ := by
    rw [div_le_iff₀ hr]
    have hh : 3*δ*r = 3*d := by dsimp only [r]; field_simp
    linarith only [hd', hh]
  have hlarge := moreau_lintegral_le hV hc hn p z hr hsl hb
  rw [← he] at hlarge
  have hmgf := rayleigh_mgf_bound hδ.le hδ₁
  have hmgfFinite : (∫⁻ t, ENNReal.ofReal (Real.exp (3*δ*t)) ∂rayleigh) < ∞ :=
    hmgf.trans_lt ENNReal.ofReal_lt_top
  have hmgfI : Integrable (fun t => Real.exp (3*δ*t)) rayleigh := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (integrable_toReal_of_lintegral_ne_top (f := fun t : ℝ => ENNReal.ofReal (Real.exp (3*δ*t)))
        (by fun_prop) hmgfFinite.ne)
  have hZfin : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x))) < ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hZ.aestronglyMeasurable
      (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr hZ |>.lt_top
  have hWint : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) := by
    have hfin := hlarge.trans_lt (ENNReal.mul_lt_top hmgfFinite hZfin)
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      (integrable_toReal_of_lintegral_ne_top (f := fun x : E => ENNReal.ofReal (Real.exp (-W x)))
        hCW.neg.rexp.measurable.ennreal_ofReal.aemeasurable hfin.ne)
  rw [← ofReal_integral_eq_lintegral_ofReal hWint (Eventually.of_forall fun _ => Real.exp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hZ (Eventually.of_forall fun _ => Real.exp_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hmgfI (Eventually.of_forall fun _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => Real.exp_nonneg _)] at hlarge
  rw [← ofReal_integral_eq_lintegral_ofReal hmgfI (Eventually.of_forall fun _ => Real.exp_nonneg _)] at hmgf
  have hpartW : 0 < partition W := integral_exp_pos hWint
  have hpartV := integral_exp_pos (f := fun x => -V x) hZ
  have hratio : partition W/partition V ≤ ∫ t, Real.exp (3*δ*t) ∂rayleigh := by
    have hprod : 0 ≤ (∫ t, Real.exp (3*δ*t) ∂rayleigh) * (∫ x, Real.exp (-V x)) :=
      mul_nonneg (integral_nonneg fun _ => Real.exp_nonneg _) hpartV.le
    exact (div_le_iff₀ hpartV).mpr ((ENNReal.ofReal_le_ofReal_iff hprod).mp hlarge)
  have hsmall := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 1+18*δ by positivity)).mp hmgf
  refine ⟨hWint, hratio, hsmall, (eventTV_gibbs_of_pointwise hZ hWint hWV).trans ?_⟩
  have hw : partition W ≤ (1+18*δ)*partition V := (div_le_iff₀ hpartV).mp (hratio.trans hsmall)
  have hv : partition V ≤ partition W :=
    integral_mono hZ hWint (fun x => Real.exp_le_exp.mpr (neg_le_neg (hWV x)))
  rw [sub_le_iff_le_add', show partition V / partition W + 18*δ =
    (partition V + 18*δ*partition W)/partition W by field_simp [hpartW.ne'],
    le_div_iff₀ hpartW, one_mul]
  nlinarith only [hw, mul_le_mul_of_nonneg_left hv (show 0 ≤ 18*δ by positivity)]


/-- Apply the local Moreau estimate to the rounded and regularized
potential from Proposition (condition). There is no separate
partition or regularity hypothesis on the proximal envelope. -/
theorem v13_rounded_moreau_partition_tv {H : E → ℝ}
    (hH : ConvexOn ℝ univ H) (hc : Continuous H) (hH₀ : H 0 = 0) (hn : ∀ x, 0 ≤ H x)
    (hd : 1 ≤ Module.finrank ℝ E) (z : E) {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6)
    (hR : 0 < R)
    (hin : ∀ x, ‖x-z‖ ≤ (Module.finrank ℝ E : ℝ)/δ → H x ≤ (Module.finrank ℝ E : ℝ))
    (hout : ∀ x, H x ≤ (Module.finrank ℝ E : ℝ) → ‖x‖ ≤ R) :
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    let W := fun y => (moreauEnvelope 1 (fun x => (V x : EReal)) y).toReal
    Integrable (fun x => Real.exp (-W x)) (volume : Measure E) ∧
    (partition W / partition V ≤ ∫ t, Real.exp (3*δ*t) ∂rayleigh) ∧
    (∫ t, Real.exp (3*δ*t) ∂rayleigh) ≤ 1+18*δ ∧
    TVTransfer.eventTV (gibbs V) (gibbs W) ≤ 18*δ := by
  intro V
  let s := δ/R^2
  have hs : 0 < s := div_pos hδ (sq_pos_of_pos hR)
  have hVW : (fun x => V x - s/2*‖x‖^2) = H := by
    funext x
    dsimp only [V, s]
    ring
  have hVs : StrongConvexOn univ s V := by
    rw [strongConvexOn_iff_convex, hVW]
    exact hH
  have hV := strongConvexOn_zero.mp (hVs.mono hs.le)
  have hVC : Continuous V := by dsimp only [V]; fun_prop
  have hVn (x : E) : 0 ≤ V x :=
    add_nonneg (hn x) (div_nonneg (mul_nonneg hs.le (sq_nonneg _)) (by norm_num))
  have hV₀ : V 0 = 0 := by simp [V, hH₀]
  have hmode (x : E) : V 0 ≤ V x := by rw [hV₀]; exact hVn x
  have hZ := gibbs_integrable_of_mode hs hVs hVC 0 hmode
  refine v13_moreau_partition_tv hV hVC hVn hZ hd z hδ hδ₁ ?_
  intro x hx
  have hh := hin x hx
  have hnorm := pow_le_pow_left₀ (norm_nonneg x) (hout x hh) 2
  have hquad : s * ‖x‖^2 ≤ δ := by
    dsimp only [s]
    calc
      δ/R^2 * ‖x‖^2 ≤ δ/R^2 * R^2 :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg hδ.le (sq_nonneg _))
      _ = δ := by field_simp
  change H x + s*‖x‖^2/2 ≤ _
  linarith only [hh, hquad, hδ₁]

end Partition

end
end ColdStartV13.MoreauPartitionTV
