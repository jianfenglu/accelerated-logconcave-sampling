import ColdStartV13.RegSpaceOperatorNorm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected

/-!
# Common true Taylor balls for actual positive-width forces
-/

namespace ColdStartV13.RegSpaceAnalyticRadius

open Filter MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceOperatorNorm
open scoped ContDiff Topology

noncomputable section

/-- A genuine analytic map agrees with its normalized Fréchet
series on any positive ball contained in the series' radius and
in the map's domain of analyticity. -/
theorem hasFPowerSeriesOnBall_of_jet_radius {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E→F) (x : E) {r : ENNReal} (hr : 0<r)
    (hf : AnalyticOnNhd ℝ f (Metric.eball x r))
    (hp : r≤(jet f x).radius) : HasFPowerSeriesOnBall f (jet f x) x r := by
  let p := jet f x
  let g := fun y:E => p.sum (y-x)
  have hg : HasFPowerSeriesOnBall g p x p.radius := by
    simpa only [g,zero_add] using (p.hasFPowerSeriesOnBall (hr.trans_le hp)).comp_sub x
  have hg' : AnalyticOnNhd ℝ g (Metric.eball x r) :=
    (hg.mono hr hp).analyticOnNhd
  have hx : x∈Metric.eball x r := by simpa using hr
  have hf' := hasFPowerSeriesAt_jet (hf x hx)
  obtain ⟨s,hs⟩ := hf'
  have hsmall : g =ᶠ[𝓝 x] f := by
    filter_upwards [Metric.eball_mem_nhds x hs.r_pos] with y hy
    exact (hs.unique (hg.mono hs.r_pos hs.r_le) hy).symm
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg'
    (convex_eball x r).isPreconnected hx hsmall.symm
  exact (hg.mono hr hp).congr heq.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the common ball of real radius R, every actual positive-width
force coefficient satisfies a uniform bound when 2R is at most its
width. The value coefficient is kept explicitly separate. -/
theorem posteriorForce_jet_envelope (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y : V ι) (R : NNReal) (hR : 2*(R:ℝ)≤r) (n : ℕ) :
    ‖jet (posteriorForce F r) y n‖*(R:ℝ)^n ≤
      max (‖jet (posteriorForce F r) y 0‖) ((a:ℝ)*r) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa only [pow_zero,mul_one] using
      le_max_left ‖jet (posteriorForce F r) y 0‖ ((a:ℝ)*r)
  have hh := mul_le_mul_of_nonneg_right
    (posteriorForce_jet_norm F ha hF hcv hL hZ hr y hn) (by positivity : (0:ℝ)≤(R:ℝ)^n)
  refine hh.trans (?_ : ((a:ℝ)*(2:ℝ)^n*r/r^n)*(R:ℝ)^n≤_ )
  have hp : 0≤2*(R:ℝ)/r := by positivity
  have h1 : 2*(R:ℝ)/r≤1 := (div_le_one₀ hr).mpr hR
  have hp1 : (2*(R:ℝ)/r)^n≤1 := by simpa using pow_le_pow_left₀ hp h1 n
  calc
    _ = (a:ℝ)*r*(2*(R:ℝ)/r)^n := by rw [div_pow,mul_pow]; ring
    _ ≤ (a:ℝ)*r*1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

/-- The actual posterior force agrees with its normalized Fréchet
expansion on each common ball with twice the radius at most the
posterior width. In particular R=h/2 is available uniformly for
the manuscript's r≥h positive-width family. -/
theorem posteriorForce_hasFPowerSeriesOnBall (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) (y : V ι) {R : NNReal} (hR : 0<R) (hRr : 2*(R:ℝ)≤r) :
    HasFPowerSeriesOnBall (posteriorForce F r) (jet (posteriorForce F r) y) y R := by
  apply hasFPowerSeriesOnBall_of_jet_radius _ _ (by exact_mod_cast hR)
  · intro x _
    exact ((posteriorForce_contDiff F ha hF hL hZ hr).contDiffAt).analyticAt
  · exact (jet (posteriorForce F r) y).le_radius_of_bound _
      (posteriorForce_jet_envelope F ha hF hcv hL hZ hr y R hRr)

end
end ColdStartV13.RegSpaceAnalyticRadius
