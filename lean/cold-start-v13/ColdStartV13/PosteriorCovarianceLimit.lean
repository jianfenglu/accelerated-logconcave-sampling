import ColdStartV13.GibbsCurvature
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quantitative force covariance under bounded changes of prior potential

A compact mollifier perturbs a convex potential by a uniformly bounded
nonnegative amount. For a fixed observation, its posterior is the
bounded exponential tilt of the original posterior by the opposite
potential perturbation. Uniform score error and this normalized tilt
bound control both first moments and the mixed second moment. The
Brascamp–Lieb inequality and the production of a uniform gradient
approximation are separate from this transfer lemma.
-/

namespace ColdStartV13.PosteriorCovarianceLimit

open MeasureTheory ProbabilityTheory Filter
open GibbsCurvature GaussianConvolution InnerProductSpace
open scoped Topology NNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Normalized tilt ratio, with respect to the unperturbed law. -/
def ratio (p : Measure X) (h : X → ℝ) (x : X) : ℝ :=
  Real.exp (h x) / ∫ z, Real.exp (h z) ∂p

theorem integrable_weight_of_nonpos (p : Measure X) [IsProbabilityMeasure p]
    {h : X → ℝ} (hc : Measurable h) (h₀ : ∀ x, h x ≤ 0) :
    Integrable (fun x => Real.exp (h x)) p :=
  (integrable_const (1 : ℝ)).mono' hc.exp.aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (h₀ x)))

theorem ratio_bounds (p : Measure X) [IsProbabilityMeasure p]
    {h : X → ℝ} (hc : Measurable h) {d : ℝ} (hd : 0 ≤ d)
    (h₁ : ∀ x, -d ≤ h x) (h₀ : ∀ x, h x ≤ 0) (x : X) :
    0 ≤ ratio p h x ∧ ratio p h x ≤ Real.exp d ∧
      |ratio p h x - 1| ≤ Real.exp d - 1 := by
  have hi := integrable_weight_of_nonpos p hc h₀
  let Z := ∫ z, Real.exp (h z) ∂p
  have hZ : 0 < Z := integral_exp_pos hi
  have hZlo : Real.exp (-d) ≤ Z := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) hi (fun a => Real.exp_le_exp.mpr (h₁ a))
  have hZhi : Z ≤ 1 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const _) (fun a => Real.exp_le_one_iff.mpr (h₀ a))
  change 0 ≤ Real.exp (h x)/Z ∧ Real.exp (h x)/Z ≤ Real.exp d ∧
    |Real.exp (h x)/Z - 1| ≤ Real.exp d - 1
  have hprod : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu : Real.exp (h x)/Z ≤ Real.exp d := by
    apply (div_le_iff₀ hZ).mpr
    exact (Real.exp_le_one_iff.mpr (h₀ x)).trans
      (by simpa only [hprod] using mul_le_mul_of_nonneg_left hZlo (Real.exp_nonneg d))
  have hlo : Real.exp (-d) ≤ Real.exp (h x)/Z :=
    (le_div_iff₀ hZ).mpr ((mul_le_of_le_one_right (Real.exp_nonneg _) hZhi).trans (Real.exp_le_exp.mpr (h₁ x)))
  have hep : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr hd
  have hem : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
  have htwo : 2 ≤ Real.exp d + Real.exp (-d) := by
    nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hep) (sub_nonneg.mpr hem)]
  refine ⟨(div_pos (Real.exp_pos _) hZ).le, hu, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

private theorem abs_mul_diff (a b c d : ℝ) :
    |a*b-c*d| ≤ |a-c| * |b| + |c| * |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  simpa only [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))

private theorem weighted_integrable {p : Measure X} {w f : X → ℝ}
    (hf : Integrable f p) (hw : Measurable w) {R : ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwR : ∀ x, w x ≤ R) :
    Integrable (fun x => w x*f x) p := by
  refine (hf.norm.const_mul R).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hw0 x)]
  exact mul_le_mul_of_nonneg_right (hwR x) (norm_nonneg _)

private theorem abs_integral_of_le {p : Measure X} {f B : X → ℝ}
    (hB : Integrable B p) {c : ℝ} (hb : ∀ x, |f x| ≤ c*B x) :
    |∫ x, f x ∂p| ≤ c*(∫ x, B x ∂p) := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hB.const_mul c)
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hb x))

/-- Difference of integrals after simultaneous bounded perturbations of
both the density and integrand. -/
private theorem weighted_integral_error {p : Measure X} {w f g B : X → ℝ}
    (hf : Integrable f p) (hg : Integrable g p) (hB : Integrable B p)
    (hw : Measurable w) {R c d : ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwR : ∀ x, w x ≤ R) (hdev : ∀ x, |w x-1| ≤ R-1)
    (hfg : ∀ x, |g x-f x| ≤ c*B x) (hfB : ∀ x, |f x| ≤ d*B x) :
    |(∫ x, w x*g x ∂p) - ∫ x, f x ∂p| ≤
      (R*c+(R-1)*d)*(∫ x, B x ∂p) := by
  rw [← integral_sub (weighted_integrable hg hw hw0 hwR) hf]
  apply abs_integral_of_le hB
  intro x
  calc
    |w x*g x-f x| ≤ |w x| * |g x-f x| + |w x-1| * |f x| := by
      simpa only [one_mul, mul_one, mul_comm] using abs_mul_diff (g x) (w x) (f x) 1
    _ ≤ R*(c*B x)+(R-1)*(d*B x) := by
      rw [abs_of_nonneg (hw0 x)]
      exact add_le_add (mul_le_mul (hwR x) (hfg x) (abs_nonneg _) ((hw0 x).trans (hwR x)))
        (mul_le_mul (hdev x) (hfB x) (abs_nonneg _) ((abs_nonneg _).trans (hdev x)))
    _ = _ := by ring

private theorem memLp_tilted_of_nonpos {p : Measure X} {h f : X → ℝ}
    (he : Integrable (fun x => Real.exp (h x)) p) (hh : ∀ x, h x ≤ 0)
    (hf : MemLp f 2 p) : MemLp f 2 (p.tilted h) := by
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mono_ac (tilted_absolutelyContinuous p h))).mpr
  apply (integrable_tilted_iff he _).mpr
  refine hf.integrable_sq.mono'
    (he.aestronglyMeasurable.smul (hf.aestronglyMeasurable.pow 2)) (Eventually.of_forall (fun x => ?_))
  have hx := Real.exp_le_one_iff.mpr (hh x)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) hx

/-- Quantitative bound for a mixed covariance, with a common L² envelope.
Both the tilt and the normalizer perturbation are included. -/
theorem covariance_delta (p : Measure X) [IsProbabilityMeasure p]
    {h B f g f' g' : X → ℝ} {d δ : ℝ}
    (hh : Measurable h) (hd : 0 ≤ d) (hlo : ∀ x, -d ≤ h x) (hhi : ∀ x, h x ≤ 0)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hB : MemLp B 2 p) (h1B : ∀ x, 1 ≤ B x)
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hb : ∀ x, |f x| ≤ B x ∧ |g x| ≤ B x)
    (hδb : ∀ x, |f' x - f x| ≤ δ ∧ |g' x - g x| ≤ δ) :
    let R := Real.exp d
    let M := ∫ x, (B x)^2 ∂p
    |covariance f' g' (p.tilted h) - covariance f g p| ≤
      (3*R*δ+R-1)*M + (R*δ+R-1)*(2*R+1)*M^2 := by
  intro R M
  let q := p.tilted h
  let w := ratio p h
  have he := integrable_weight_of_nonpos p hh hhi
  have hq : IsProbabilityMeasure q := isProbabilityMeasure_tilted he
  have hR : 0 ≤ R := Real.exp_nonneg d
  have hB0 (x : X) : 0 ≤ B x := (zero_le_one.trans (h1B x))
  have hBB (x : X) : B x ≤ (B x)^2 := by nlinarith only [mul_nonneg (hB0 x) (sub_nonneg.mpr (h1B x))]
  have hM := hB.integrable_sq
  have hM0 : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  have hw : Measurable w := hh.exp.div_const _
  have hw0 (x : X) : 0 ≤ w x := (ratio_bounds p hh hd hlo hhi x).1
  have hwR (x : X) : w x ≤ R := (ratio_bounds p hh hd hlo hhi x).2.1
  have hwdev (x : X) : |w x-1| ≤ R-1 := (ratio_bounds p hh hd hlo hhi x).2.2
  have hfb (x : X) : |f' x| ≤ 2*B x := by
    have hh' := (abs_sub_abs_le_abs_sub (f' x) (f x)).trans (hδb x).1
    linarith only [hh', (hb x).1, hδ1, h1B x]
  have hgb (x : X) : |g' x| ≤ 2*B x := by
    have hh' := (abs_sub_abs_le_abs_sub (g' x) (g x)).trans (hδb x).2
    linarith only [hh', (hb x).2, hδ1, h1B x]
  have hlp (u : X → ℝ) {c : ℝ} (hc : Measurable u) (hu : ∀ x, |u x| ≤ c*B x) :
      MemLp u 2 p :=
    (hB.const_mul c).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hu x)
  have hfLp := hlp f hf (c:=1) (fun x => by simpa only [one_mul] using (hb x).1)
  have hgLp := hlp g hg (c:=1) (fun x => by simpa only [one_mul] using (hb x).2)
  have hf'Lp := hlp f' hf' hfb
  have hg'Lp := hlp g' hg' hgb
  have hf'q := memLp_tilted_of_nonpos he hhi hf'Lp
  have hg'q := memLp_tilted_of_nonpos he hhi hg'Lp
  have htilt (u : X → ℝ) : (∫ x, u x ∂q) = ∫ x, w x*u x ∂p := by
    simp only [q, w, ratio, integral_tilted, smul_eq_mul]
  have hmean_delta (u u' : X → ℝ) (hi : MemLp u 2 p) (hi' : MemLp u' 2 p)
      (hu : ∀ x, |u x| ≤ B x) (hud : ∀ x, |u' x-u x| ≤ δ) :
      |(∫ x, u' x ∂q) - ∫ x, u x ∂p| ≤ (R*δ+R-1)*M := by
    rw [htilt]
    have hδ₂ (x : X) : |u' x-u x| ≤ δ*(B x)^2 :=
      (hud x).trans (le_mul_of_one_le_right hδ (by nlinarith [h1B x, hBB x]))
    have he' := weighted_integral_error (hi.integrable (by norm_num))
      (hi'.integrable (by norm_num)) hM hw hw0 hwR hwdev (d:=1) hδ₂
      (fun x => by simpa only [one_mul] using (hu x).trans (hBB x))
    linarith only [he']
  have ham := hmean_delta f f' hfLp hf'Lp (fun x => (hb x).1) (fun x => (hδb x).1)
  have hbm := hmean_delta g g' hgLp hg'Lp (fun x => (hb x).2) (fun x => (hδb x).2)
  have hma : |∫ x, f x ∂p| ≤ M := by
    simpa only [one_mul] using abs_integral_of_le hM (c:=1)
      (fun x => by simpa only [one_mul] using (hb x).1.trans (hBB x))
  have hmb : |∫ x, g' x ∂q| ≤ 2*R*M := by
    rw [htilt]
    refine abs_integral_of_le hM (fun x => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 x)]
    calc
      w x * |g' x| ≤ R * (2*B x) :=
        mul_le_mul (hwR x) (hgb x) (abs_nonneg _) hR
      _ = (2*R)*B x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBB x) (by positivity)
  have hprod_delta (x : X) : |f' x*g' x-f x*g x| ≤ 3*δ*(B x)^2 := by
    calc
      _ ≤ |f' x-f x| * |g' x| + |f x| * |g' x-g x| := abs_mul_diff _ _ _ _
      _ ≤ δ*(2*B x) + B x * δ :=
        add_le_add (mul_le_mul (hδb x).1 (hgb x) (abs_nonneg _) hδ)
          (mul_le_mul (hb x).1 (hδb x).2 (abs_nonneg _) (hB0 x))
      _ = (3*δ)*B x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBB x) (by positivity)
  have hProd : |(∫ x, f' x*g' x ∂q) - ∫ x, f x*g x ∂p| ≤ (3*R*δ+R-1)*M := by
    rw [htilt]
    have hbase (x : X) : |(f*g) x| ≤ 1*(B x)^2 := by
      simpa only [Pi.mul_apply, one_mul, abs_mul, sq] using
        mul_le_mul (hb x).1 (hb x).2 (abs_nonneg _) (hB0 x)
    have hi := weighted_integral_error (hfLp.integrable_mul hgLp) (hf'Lp.integrable_mul hg'Lp)
      hM hw hw0 hwR hwdev hprod_delta hbase
    simp only [Pi.mul_apply] at hi
    linarith only [hi]
  have hMeans : |(∫ x, f' x ∂q)*(∫ x, g' x ∂q) - (∫ x, f x ∂p)*(∫ x, g x ∂p)| ≤
      (R*δ+R-1)*(2*R+1)*M^2 := by
    calc
      _ ≤ _ := abs_mul_diff _ _ _ _
      _ ≤ ((R*δ+R-1)*M)*(2*R*M) + M*((R*δ+R-1)*M) :=
        add_le_add (mul_le_mul ham hmb (abs_nonneg _) ((abs_nonneg _).trans ham))
          (mul_le_mul hma hbm (abs_nonneg _) hM0)
      _ = _ := by ring
  change |covariance f' g' q - covariance f g p| ≤ _
  rw [covariance_eq_sub hf'q hg'q, covariance_eq_sub hfLp hgLp]
  change |((∫ x, f' x*g' x ∂q) - (∫ x, f' x ∂q)*(∫ x, g' x ∂q)) -
    ((∫ x, f x*g x ∂p) - (∫ x, f x ∂p)*(∫ x, g x ∂p))| ≤ _
  calc
    _ ≤ |(∫ x, f' x*g' x ∂q) - ∫ x, f x*g x ∂p| +
        |(∫ x, f' x ∂q)*(∫ x, g' x ∂q) - (∫ x, f x ∂p)*(∫ x, g x ∂p)| := by
      let A := (∫ x, f' x*g' x ∂q) - ∫ x, f x*g x ∂p
      let B := (∫ x, f' x ∂q)*(∫ x, g' x ∂q) - (∫ x, f x ∂p)*(∫ x, g x ∂p)
      have hh : |A-B| ≤ |A|+|B| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le A (-B)
      convert hh using 1
      dsimp only [A, B]
      congr 1
      ring
    _ ≤ _ := add_le_add hProd hMeans

section Gibbs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem posterior_integrable_exp {U : E → ℝ}
    (hU : Continuous U) (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y : E) :
    Integrable (fun x => Real.exp (-U x + -‖x-y‖^2/(2*r^2))) (volume : Measure E) := by
  have hc : Continuous (fun x => Real.exp (-U x + -‖x-y‖^2/(2*r^2))) :=
    (hU.neg.add (((continuous_id'.sub continuous_const).norm.pow 2).neg.div_const _)).rexp
  refine hZ.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

/-- The actual perturbed posterior is the exponential tilt of the
original posterior, with no unnormalized factor left over. -/
theorem posterior_perturbation_eq {U U' : E → ℝ}
    (hU : Continuous U)
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hZ' : Integrable (fun x => Real.exp (-U' x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y : E) :
    posterior (gibbs U') r y =
      (posterior (gibbs U) r y).tilted (fun x => U x - U' x) := by
  let f := fun x => -U x
  let f' := fun x => -U' x
  let q := fun x : E => -‖x-y‖^2/(2*r^2)
  let v := fun x => U x - U' x
  have hp : Integrable (fun x => Real.exp ((f+q) x)) (volume : Measure E) :=
    posterior_integrable_exp hU hZ hr y
  change (volume.tilted f').tilted q = ((volume.tilted f).tilted q).tilted v
  rw [tilted_tilted hZ', tilted_tilted hZ, tilted_tilted hp]
  apply tilted_congr
  filter_upwards with x
  simp only [Pi.add_apply, f, v]
  ring

/-- A single quantitative posterior covariance comparison for the two
genuine Gibbs posteriors and the two genuine prior score fields.
Finite normalizing integrals for the perturbed prior are derived. -/
theorem posterior_covariance_delta {U U' : E → ℝ}
    (hU : ContDiff ℝ 1 U) (hU' : ContDiff ℝ 1 U')
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {d δ : ℝ} (hd : 0 ≤ d) (hpot : ∀ x, 0 ≤ U' x-U x ∧ U' x-U x ≤ d)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {r : ℝ} (hr : 0 < r) (y v w : E)
    (B : E → ℝ) (hB : MemLp B 2 (posterior (gibbs U) r y)) (hB1 : ∀ x, 1 ≤ B x)
    (hb : ∀ x, |fderiv ℝ U x v| ≤ B x ∧ |fderiv ℝ U x w| ≤ B x)
    (herror : ∀ x, |fderiv ℝ U' x v - fderiv ℝ U x v| ≤ δ ∧
      |fderiv ℝ U' x w - fderiv ℝ U x w| ≤ δ) :
    let P := posterior (gibbs U) r y
    let Q := posterior (gibbs U') r y
    let R := Real.exp d
    let M := ∫ x, (B x)^2 ∂P
    |covariance (fun x => fderiv ℝ U' x v) (fun x => fderiv ℝ U' x w) Q -
      covariance (fun x => fderiv ℝ U x v) (fun x => fderiv ℝ U x w) P| ≤
      (3*R*δ+R-1)*M + (R*δ+R-1)*(2*R+1)*M^2 := by
  intro P Q R M
  have hgrad : Continuous (fderiv ℝ U) := (hU.fderiv_right (m:=0) (by norm_num)).continuous
  have hgrad' : Continuous (fderiv ℝ U') := (hU'.fderiv_right (m:=0) (by norm_num)).continuous
  have hZ' : Integrable (fun x => Real.exp (-U' x)) (volume : Measure E) := by
    refine hZ.mono' hU'.continuous.neg.rexp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    linarith only [(hpot x).1]
  have hμ : IsProbabilityMeasure (gibbs U) := gibbs_probability hZ
  have hp : IsProbabilityMeasure P := by
    have hC : 0 < ((Real.sqrt (2*Real.pi*r^2))⁻¹)^Module.finrank ℝ E := by positivity
    exact ((ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives
      (gibbs U) (sq_pos_of_pos hr) hC).1 y).1
  have heq : Q = P.tilted (fun x => U x-U' x) := posterior_perturbation_eq hU.continuous hZ hZ' hr y
  rw [heq]
  refine covariance_delta P (hU.continuous.sub hU'.continuous).measurable hd
    (fun x => ?_) (fun x => ?_) hδ hδ1 hB hB1
    ((hgrad.clm_apply continuous_const).measurable)
    ((hgrad.clm_apply continuous_const).measurable)
    ((hgrad'.clm_apply continuous_const).measurable)
    ((hgrad'.clm_apply continuous_const).measurable) hb herror
  · linarith only [(hpot x).2]
  · linarith only [(hpot x).1]

/-- A concrete envelope for both directional scores. -/
theorem posterior_score_envelope {U : E → ℝ} {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v w : E) :
    ∃ B : E → ℝ, MemLp B 2 (posterior (gibbs U) r y) ∧ (∀ x, 1 ≤ B x) ∧
      ∀ x, |fderiv ℝ U x v| ≤ B x ∧ |fderiv ℝ U x w| ≤ B x := by
  let p := posterior (gibbs U) r y
  have hi : IsProbabilityMeasure (gibbs U) := gibbs_probability hZ
  have hp : IsProbabilityMeasure p ∧ MemLp (id : E → E) 2 p :=
    (ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives
      (gibbs U) (sq_pos_of_pos hr) (C:=1) zero_lt_one).1 y
  have hp1 : IsProbabilityMeasure p := hp.1
  have hN : MemLp (fun x : E => ‖x‖) 2 p := hp.2.norm
  let D := fderiv ℝ U
  let A := fun x : E => ‖D 0‖ + (L:ℝ)*‖x‖
  let C := ‖v‖+‖w‖
  let B := fun x => 1+C*A x
  have hA : MemLp A 2 p := (memLp_const (‖D 0‖)).add (hN.const_mul (L:ℝ))
  have hB : MemLp B 2 p := (memLp_const (1:ℝ)).add (hA.const_mul C)
  have hAL (x : E) : ‖D x‖ ≤ A x := by
    have hx : ‖D x-D 0‖ ≤ (L:ℝ)*‖x-0‖ := hLip.norm_sub_le x 0
    rw [sub_zero] at hx
    calc
      _ = ‖(D x-D 0)+D 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖D x-D 0‖ + ‖D 0‖ := norm_add_le _ _
      _ ≤ (L:ℝ)*‖x‖ + ‖D 0‖ := add_le_add hx le_rfl
      _ = A x := add_comm _ _
  have hA0 (x : E) : 0 ≤ A x := (norm_nonneg _).trans (hAL x)
  have hC0 : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have htest (x u : E) (hu : ‖u‖ ≤ C) : |D x u| ≤ B x := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖D x‖*‖u‖ := ContinuousLinearMap.le_opNorm (D x) u
      _ ≤ A x*C := mul_le_mul (hAL x) hu (norm_nonneg _) (hA0 x)
      _ = C*A x := mul_comm _ _
      _ ≤ B x := le_add_of_nonneg_left zero_le_one
  exact ⟨B, hB, fun x => le_add_of_nonneg_right (mul_nonneg hC0 (hA0 x)), fun x =>
    ⟨htest x v (le_add_of_nonneg_right (norm_nonneg w)),
      htest x w (le_add_of_nonneg_left (norm_nonneg v))⟩⟩

/-- Given a uniformly convergent sequence of first derivatives on top of
one-sided uniform potential convergence, the real score covariances of
the actual normalized posterior measures converge. A fixed Lipschitz
bound of the original derivative generates the common envelope; the
perturbed potentials need no curvature or moment hypotheses. -/
theorem tendsto_posterior_covariance {U : E → ℝ} {Uₙ : ℕ → E → ℝ}
    (hU : ContDiff ℝ 1 U) (hUₙ : ∀ n, ContDiff ℝ 1 (Uₙ n)) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {r : ℝ} (hr : 0 < r) (y v w : E)
    {d δ : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hδ0 : ∀ n, 0 ≤ δ n)
    (hd : Tendsto d atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hpot : ∀ n x, 0 ≤ Uₙ n x-U x ∧ Uₙ n x-U x ≤ d n)
    (herror : ∀ n x, |fderiv ℝ (Uₙ n) x v - fderiv ℝ U x v| ≤ δ n ∧
      |fderiv ℝ (Uₙ n) x w - fderiv ℝ U x w| ≤ δ n) :
    Tendsto (fun n => covariance (fun x => fderiv ℝ (Uₙ n) x v)
      (fun x => fderiv ℝ (Uₙ n) x w) (posterior (gibbs (Uₙ n)) r y)) atTop
      (𝓝 (covariance (fun x => fderiv ℝ U x v) (fun x => fderiv ℝ U x w)
        (posterior (gibbs U) r y))) := by
  obtain ⟨B, hB, hB1, hBc⟩ := posterior_score_envelope hLip hZ hr y v w
  let P := posterior (gibbs U) r y
  let M := ∫ x, (B x)^2 ∂P
  let H := fun (t : ℝ × ℝ) => (3*Real.exp t.1*t.2+Real.exp t.1-1)*M +
    (Real.exp t.1*t.2+Real.exp t.1-1)*(2*Real.exp t.1+1)*M^2
  have hH : Continuous H := by unfold H; fun_prop
  have ht : Tendsto (fun n => H (d n, δ n)) atTop (𝓝 0) := by
    have ht' := (hH.continuousAt (x:=(0, 0))).tendsto.comp (hd.prodMk_nhds hδ)
    simpa [H, Function.comp_def] using ht'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [(tendsto_order.mp hδ).2 1 zero_lt_one] with n hn
  simpa only [Real.norm_eq_abs, H, M, P] using
    posterior_covariance_delta hU (hUₙ n) hZ (hd0 n) (hpot n) (hδ0 n) hn.le hr y v w
      B hB hB1 hBc (herror n)

/-- Uniform first derivative approximation by exactly the symmetric,
normalized compact bump convolution used in CurvatureBridge. -/
theorem bump_fderiv_error {U : E → ℝ} (hU : ContDiff ℝ 1 U) {L : ℝ≥0}
    (hL : LipschitzWith L (fderiv ℝ U)) (b : ContDiffBump (0 : E)) (x₀ : E) :
    ‖fderiv ℝ (CurvatureBridge.mollify volume (b.normed volume) U) x₀ -
      fderiv ℝ U x₀‖ ≤ (L:ℝ)*b.rOut := by
  let μ : Measure E := volume
  let g := b.normed μ
  let D := fderiv ℝ U
  have hD : Continuous D := (hU.fderiv_right (m:=0) (by norm_num)).continuous
  have hc : Continuous g := b.continuous_normed
  have hs : HasCompactSupport g := b.hasCompactSupport_normed
  have hg0 (x : E) : 0 ≤ g x := b.nonneg_normed x
  have hgi : Integrable g μ := b.integrable_normed
  have hgm : ∫ x, g x ∂μ = 1 := b.integral_normed
  have hgR {z : E} (hz : g z ≠ 0) : ‖z‖ ≤ b.rOut := by
    have hz' : z ∈ Function.support (b.normed μ) := hz
    rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hz'
    exact hz'.le
  let bound := ‖D x₀‖ + (L:ℝ)*(1+b.rOut)
  let G := fun x z => g z * U (x-z)
  let G' := fun x z => g z • D (x-z)
  have hGc (x : E) : Continuous (G x) :=
    hc.mul (hU.continuous.comp (continuous_const.sub continuous_id'))
  have hG'c (x : E) : Continuous (G' x) :=
    hc.smul (hD.comp (continuous_const.sub continuous_id'))
  have hI (x : E) : Integrable (G x) μ :=
    (hGc x).integrable_of_hasCompactSupport (hs.mul_right (f':=fun z => U (x-z)))
  have hI' (x : E) : Integrable (G' x) μ :=
    (hG'c x).integrable_of_hasCompactSupport (hs.smul_right (f':=fun z => D (x-z)))
  have hbound (z x : E) (hx : x ∈ Metric.ball x₀ (1:ℝ)) : ‖G' x z‖ ≤ g z*bound := by
    by_cases hz : g z = 0
    · simp [G', hz]
    have hx' : ‖x-x₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hdx : ‖D (x-z)-D x₀‖ ≤ (L:ℝ)*‖(x-z)-x₀‖ := hL.norm_sub_le _ _
    have hn : ‖(x-z)-x₀‖ ≤ 1+b.rOut := by
      rw [show (x-z)-x₀ = (x-x₀)-z by abel]
      exact (norm_sub_le _ _).trans (add_le_add hx'.le (hgR hz))
    have hh : ‖D (x-z)‖ ≤ bound := by
      have htriangle : ‖D (x-z)‖ ≤ ‖D (x-z)-D x₀‖+‖D x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (D (x-z)-D x₀) (D x₀)
      have hmul := mul_le_mul_of_nonneg_left hn L.coe_nonneg
      dsimp only [bound]
      linarith only [htriangle, hdx, hmul]
    dsimp only [G']
    rw [norm_smul, Real.norm_of_nonneg (hg0 z)]
    exact mul_le_mul_of_nonneg_left hh (hg0 z)
  have hder (z x : E) : HasFDerivAt (fun q => G q z) (G' x z) x := by
    have hh :=
      ((hU.differentiable (by norm_num) (x-z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
    simpa only [G, G', D, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      hh.const_mul (g z)
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ:=μ) (F:=G) (F':=G') (bound:=fun z => g z*bound)
    (Metric.ball_mem_nhds x₀ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun x => (hGc x).aestronglyMeasurable) (hI x₀)
    (hG'c x₀).aestronglyMeasurable (Eventually.of_forall hbound) (hgi.mul_const _)
    (Eventually.of_forall (fun z x _ => hder z x))
  have heq : fderiv ℝ (CurvatureBridge.mollify volume (b.normed volume) U) x₀ =
      ∫ z, G' x₀ z ∂μ := hdiff.fderiv
  let Δ := fun z => G' x₀ z - g z • D x₀
  have hconst : ∫ z, g z • D x₀ ∂μ = D x₀ := by
    rw [integral_smul_const, hgm, one_smul]
  have hΔ : ∫ z, Δ z ∂μ =
      fderiv ℝ (CurvatureBridge.mollify volume (b.normed volume) U) x₀ - D x₀ := by
    unfold Δ
    rw [integral_sub (hI' _) (hgi.smul_const _), hconst, heq]
  rw [← hΔ, ← one_mul ((L:ℝ)*b.rOut), ← hgm, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hgi.mul_const _) (Eventually.of_forall (fun z => ?_))
  by_cases hz : g z = 0
  · simp [Δ, G', hz]
  have hh := hL.norm_sub_le (x₀-z) x₀
  rw [show (x₀-z)-x₀ = -z by abel, norm_neg] at hh
  unfold Δ G'
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hg0 z)]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (hgR hz) L.coe_nonneg)) (hg0 z)

/-- Covariance convergence for an explicit shrinking sequence of the
same mollifiers used for the C¹,¹-to-C² curvature transfer. All
moment and error inputs to the quantitative bridge are discharged. -/
theorem tendsto_bump_posterior_covariance {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ U))
    {m : ℝ} (hm : 0 < m) (hsc : StrongConvexOn Set.univ m U) (x₀ : E)
    (hmode : ∀ x, U x₀ ≤ U x) {r : ℝ} (hr : 0 < r) (y v w : E)
    (b : ℕ → ContDiffBump (0 : E)) (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    let Uₙ := fun n => CurvatureBridge.mollify volume ((b n).normed volume) U
    Tendsto (fun n => covariance (fun x => fderiv ℝ (Uₙ n) x v)
      (fun x => fderiv ℝ (Uₙ n) x w) (posterior (gibbs (Uₙ n)) r y)) atTop
      (𝓝 (covariance (fun x => fderiv ℝ U x v) (fun x => fderiv ℝ U x w)
        (posterior (gibbs U) r y))) := by
  intro Uₙ
  have hB := CurvatureBridge.bounds_of_strongConvex_lipschitz hsc
    (hU.differentiable (by norm_num)) hL.norm_sub_le
  have hmoll n := hB.bump volume hU.continuous hm.le L.coe_nonneg (b n)
  let d := fun n => (L:ℝ)*(b n).rOut^2/2
  let δ := fun n => (L:ℝ)*(b n).rOut*(‖v‖+‖w‖)
  have hdt : Tendsto d atTop (𝓝 0) := by simpa [d] using ((hb.pow 2).const_mul (L:ℝ)).div_const 2
  have hδt : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (hb.const_mul (L:ℝ)).mul_const (‖v‖+‖w‖)
  refine tendsto_posterior_covariance hU (fun n => (hmoll n).1.of_le (by norm_num)) hL
    (gibbs_integrable_of_mode hm hsc hU.continuous x₀ hmode) hr y v w
    (fun n => by unfold d; positivity)
    (fun n => mul_nonneg (mul_nonneg L.coe_nonneg (b n).rOut_pos.le)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) hdt hδt
    (fun n x => ?_) (fun n x => ?_)
  · have h := (hmoll n).2.2 x
    change U x ≤ Uₙ n x ∧ Uₙ n x ≤ U x + d n at h
    constructor <;> linarith only [h.1, h.2]
  · have hnorm := bump_fderiv_error hU hL (b n) x
    change ‖fderiv ℝ (Uₙ n) x-fderiv ℝ U x‖ ≤ (L:ℝ)*(b n).rOut at hnorm
    constructor
    · rw [← Real.norm_eq_abs, ← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnorm (le_add_of_nonneg_right (norm_nonneg w)) (norm_nonneg _)
          (mul_nonneg L.coe_nonneg (b n).rOut_pos.le))
    · rw [← Real.norm_eq_abs, ← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnorm (le_add_of_nonneg_left (norm_nonneg v)) (norm_nonneg _)
          (mul_nonneg L.coe_nonneg (b n).rOut_pos.le))

/-- The same bounded posterior tilt controls position covariance.  Only
the potentials, not their gradients, are needed in this comparison. -/
theorem tendsto_posterior_position_covariance {U : E → ℝ} {Uₙ : ℕ → E → ℝ}
    (hc : Continuous U) (hcₙ : ∀ n, Continuous (Uₙ n))
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {d : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0))
    (hpot : ∀ n x, 0 ≤ Uₙ n x-U x ∧ Uₙ n x-U x ≤ d n) {r : ℝ}
    (hr : 0 < r) (y v w : E) :
    Tendsto (fun n => covarianceBilin (posterior (gibbs (Uₙ n)) r y) v w) atTop
      (𝓝 (covarianceBilin (posterior (gibbs U) r y) v w)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := posterior (gibbs U) r y
  let Q := fun n => posterior (gibbs (Uₙ n)) r y
  let F := fun x => inner ℝ v x
  let G := fun x => inner ℝ w x
  have hZₙ (n : ℕ) : Integrable (fun x => Real.exp (-Uₙ n x)) (volume : Measure E) := by
    refine hZ.mono' (hcₙ n).neg.rexp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    linarith only [(hpot n x).1]
  have post2 (μ : Measure E) [IsProbabilityMeasure μ] :
      IsProbabilityMeasure (posterior μ r y) ∧ MemLp (id : E → E) 2 (posterior μ r y) :=
    (ColdStartV13.Reuse.Samplinglib.GaussianConvolutionRegularity.gaussian_convolution_derivatives
      μ (sq_pos_of_pos hr) (C:=1) zero_lt_one).1 y
  have hμ : IsProbabilityMeasure (gibbs U) := gibbs_probability hZ
  have hp : IsProbabilityMeasure P ∧ MemLp (id : E → E) 2 P := post2 (gibbs U)
  have hp1 : IsProbabilityMeasure P := hp.1
  have hq (n : ℕ) : IsProbabilityMeasure (Q n) ∧ MemLp (id : E → E) 2 (Q n) := by
    have hi : IsProbabilityMeasure (gibbs (Uₙ n)) := gibbs_probability (hZₙ n)
    exact post2 (gibbs (Uₙ n))
  have hpc : covarianceBilin P v w = covariance F G P := covarianceBilin_apply_eq_cov hp.2 v w
  have hqc (n : ℕ) : covarianceBilin (Q n) v w = covariance F G (Q n) := by
    have hq1 : IsProbabilityMeasure (Q n) := (hq n).1
    exact covarianceBilin_apply_eq_cov (hq n).2 v w
  let C : ℝ := ‖v‖+‖w‖
  let B := fun x : E => 1+C*‖x‖
  have hBN : MemLp (fun x : E => ‖x‖) 2 P := hp.2.norm
  have hB : MemLp B 2 P := (memLp_const (1:ℝ)).add (hBN.const_mul C)
  have hB1 (x : E) : 1 ≤ B x := le_add_of_nonneg_right
    (mul_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg w)) (norm_nonneg x))
  have htest (u x : E) (hu : ‖u‖ ≤ C) : |inner ℝ u x| ≤ B x := by
    calc
      _ ≤ ‖u‖*‖x‖ := abs_real_inner_le_norm u x
      _ ≤ C*‖x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg x)
      _ ≤ B x := le_add_of_nonneg_left zero_le_one
  have hb (x : E) : |F x| ≤ B x ∧ |G x| ≤ B x :=
    ⟨htest v x (le_add_of_nonneg_right (norm_nonneg w)),
      htest w x (le_add_of_nonneg_left (norm_nonneg v))⟩
  have hF : Measurable F := (innerSL ℝ v).continuous.measurable
  have hG : Measurable G := (innerSL ℝ w).continuous.measurable
  let M := ∫ x, (B x)^2 ∂P
  let H := fun t : ℝ => (Real.exp t-1)*M+(Real.exp t-1)*(2*Real.exp t+1)*M^2
  have hH : Continuous H := by unfold H; fun_prop
  have ht : Tendsto (fun n => H (d n)) atTop (𝓝 0) := by
    simpa [H, Function.comp_def] using (hH.continuousAt (x:=0)).tendsto.comp hd
  change Tendsto (fun n => covarianceBilin (Q n) v w) atTop (𝓝 (covarianceBilin P v w))
  have hFn : (fun n => covarianceBilin (Q n) v w) = fun n => covariance F G (Q n) :=
    funext hqc
  rw [hFn, hpc, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have htilt : Q n = P.tilted (fun x => U x - Uₙ n x) :=
    posterior_perturbation_eq hc hZ (hZₙ n) hr y
  rw [htilt]
  have hb' := covariance_delta P (h:=fun x : E => U x - Uₙ n x) ((hc.sub (hcₙ n)).measurable) (hd0 n)
    (fun x => by linarith only [(hpot n x).2]) (fun x => by linarith only [(hpot n x).1])
    (δ:=0) le_rfl zero_le_one hB hB1 hF hG hF hG hb
    (fun x => by simp only [sub_self, abs_zero, le_refl, and_self])
  simpa only [Real.norm_eq_abs, mul_zero, zero_add, H, M] using hb'

/-- The observation Hessian itself converges pointwise in all tested
directions, using its Gaussian position-covariance identity rather
than differentiating a pointwise limit. -/
theorem tendsto_posterior_hessian {U : E → ℝ} {Uₙ : ℕ → E → ℝ}
    (hc : Continuous U) (hcₙ : ∀ n, Continuous (Uₙ n))
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {d : ℕ → ℝ} (hd0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0))
    (hpot : ∀ n x, 0 ≤ Uₙ n x-U x ∧ Uₙ n x-U x ≤ d n) {r : ℝ}
    (hr : 0 < r) (y v w : E) :
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs (Uₙ n)) r)) y v w) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs U) r)) y v w)) := by
  have hZₙ (n : ℕ) : Integrable (fun x => Real.exp (-Uₙ n x)) (volume : Measure E) := by
    refine hZ.mono' (hcₙ n).neg.rexp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    linarith only [(hpot n x).1]
  have hμ : IsProbabilityMeasure (gibbs U) := gibbs_probability hZ
  have he (n : ℕ) := by
    have hν : IsProbabilityMeasure (gibbs (Uₙ n)) := gibbs_probability (hZₙ n)
    exact posterior_hessian_eq (gibbs (Uₙ n)) hr y v w
  have hFn : (fun n => fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs (Uₙ n)) r)) y v w) =
      fun n => (r^2)⁻¹ * inner ℝ v w - (r^4)⁻¹ *
        covarianceBilin (posterior (gibbs (Uₙ n)) r y) v w := funext he
  rw [hFn, posterior_hessian_eq (gibbs U) hr y v w]
  exact tendsto_const_nhds.sub
    ((tendsto_posterior_position_covariance hc hcₙ hZ hd0 hd hpot hr y v w).const_mul _)

/-- For the very same mollifiers as the converging score covariance,
the genuine Gaussian posterior Hessian has its correct directional
limit. -/
theorem tendsto_bump_posterior_hessian {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ U))
    {m : ℝ} (hm : 0 < m) (hsc : StrongConvexOn Set.univ m U) (x₀ : E)
    (hmode : ∀ x, U x₀ ≤ U x) {r : ℝ} (hr : 0 < r) (y v w : E)
    (b : ℕ → ContDiffBump (0 : E)) (hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) :
    let Uₙ := fun n => CurvatureBridge.mollify volume ((b n).normed volume) U
    Tendsto (fun n => fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs (Uₙ n)) r)) y v w) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs U) r)) y v w)) := by
  intro Uₙ
  have hB := CurvatureBridge.bounds_of_strongConvex_lipschitz hsc
    (hU.differentiable (by norm_num)) hL.norm_sub_le
  have hmoll n := hB.bump volume hU.continuous hm.le L.coe_nonneg (b n)
  let d := fun n => (L:ℝ)*(b n).rOut^2/2
  have hdt : Tendsto d atTop (𝓝 0) := by simpa [d] using ((hb.pow 2).const_mul (L:ℝ)).div_const 2
  refine tendsto_posterior_hessian hU.continuous (fun n => (hmoll n).1.continuous)
    (gibbs_integrable_of_mode hm hsc hU.continuous x₀ hmode) (fun n => by unfold d; positivity)
    hdt (fun n x => ?_) hr y v w
  have hx := (hmoll n).2.2 x
  change U x ≤ Uₙ n x ∧ Uₙ n x ≤ U x + d n at hx
  constructor <;> linarith only [hx.1, hx.2]

end Gibbs

end
end ColdStartV13.PosteriorCovarianceLimit
