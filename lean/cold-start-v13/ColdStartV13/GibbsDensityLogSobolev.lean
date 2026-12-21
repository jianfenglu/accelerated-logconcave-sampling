import ColdStartV13.BumpGibbsLogSobolev
import AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff

/-!
# Log-Sobolev on finite-energy C¹ density tests

An expanding radial cutoff gives convergence of the true mass and Dirichlet
energy, and Fatou for the shifted nonnegative entropy integrand gives both
entropy integrability and the inequality. In particular entropy need not
be assumed integrable to use the function-form result.
-/

namespace ColdStartV13.GibbsDensityLogSobolev

open MeasureTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy ColdStartV13.BumpGibbsLogSobolev
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem fatou_of_integral_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {gn : ℕ → X → ℝ} {L : ℕ → ℝ} {c : ℝ}
    (hg : Measurable g) (hGn : ∀ n, Integrable (gn n) μ)
    (hgn : ∀ n, Measurable (gn n))
    (hg₀ : ∀ x, 0 ≤ g x) (hgn₀ : ∀ n x, 0 ≤ gn n x)
    (ht : ∀ x, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hL : Tendsto L atTop (𝓝 c))
    (hL₀ : ∀ n, (∫ x, gn n x ∂μ) ≤ L n) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ c := by
  have hgc' (x : X) : liminf (fun n => ENNReal.ofReal (gn n x)) atTop = ENNReal.ofReal (g x) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x)).liminf_eq
  have hfa := lintegral_liminf_le (μ:=μ) (u:= (atTop : Filter ℕ))
    (f:=fun n x => ENNReal.ofReal (gn n x)) (fun n => (hgn n).ennreal_ofReal)
  simp_rw [hgc'] at hfa
  have hB : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal c := by
    apply hfa.trans
    have hk : Tendsto (fun n => ENNReal.ofReal (L n)) atTop (𝓝 (ENNReal.ofReal c)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
    rw [← hk.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hGn n) (Eventually.of_forall (hgn₀ n))]
      exact ENNReal.ofReal_le_ofReal (hL₀ n))
  have hIg : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)).2 (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hLnn (n : ℕ) : 0 ≤ L n := (integral_nonneg (hgn₀ n)).trans (hL₀ n)
  have hcn : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds hL (Eventually.of_forall hLnn)
  rw [← ofReal_integral_eq_lintegral_ofReal hIg (Eventually.of_forall hg₀)] at hB
  exact ⟨hIg, (ENNReal.ofReal_le_ofReal_iff hcn).mp hB⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_pointwise_eventually (f : E → ℝ) (x : E) :
    ∀ᶠ n : ℕ in atTop, (fun y => radialSmoothCutoff ((n:ℝ)+1) y * f y) =ᶠ[𝓝 x] f := by
  have hR : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hR.eventually (eventually_gt_atTop (‖x‖ + 1))] with n hn
  refine Metric.eventually_nhds_iff.mpr ⟨1,zero_lt_one,?_⟩
  intro y hy
  have hb : ‖y‖ ≤ ‖x‖ + ‖y-x‖ := by
    calc
      ‖y‖ = ‖x + (y-x)‖ := by congr 1; abel
      _ ≤ ‖x‖+‖y-x‖ := norm_add_le _ _
  rw [dist_eq_norm] at hy
  have hc : radialSmoothCutoff ((n:ℝ)+1) y = 1 :=
    radialSmoothCutoff_eq_one_of_norm_le (by positivity) (by linarith)
  simp only [hc,one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff_squared_energy_le {f : E → ℝ} (hf : Differentiable ℝ f)
    {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ x : E, ‖fderiv ℝ (radialSmoothCutoff R : E → ℝ) x‖ ≤ C/R) (x : E) :
    ‖fderiv ℝ (fun y => radialSmoothCutoff R y*f y) x‖^2 ≤
      2*‖fderiv ℝ f x‖^2 + 2*C^2*(f x)^2 := by
  have hRp := zero_lt_one.trans_le hR
  have hc := (radialSmoothCutoff_contDiff (E:=E) hRp).differentiable (by simp)
  rw [fderiv_fun_mul (hc x) (hf x)]
  have hDR := (hb x).trans (div_le_self hC hR)
  have hcc := radialSmoothCutoff_mem_Icc R x
  have hN : ‖radialSmoothCutoff R x • fderiv ℝ f x + f x •
      fderiv ℝ (radialSmoothCutoff R) x‖ ≤ ‖fderiv ℝ f x‖ + C*|f x| := by
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hcc.1]
    have h1 := mul_le_mul_of_nonneg_right hcc.2 (norm_nonneg (fderiv ℝ f x))
    have h2 := mul_le_mul_of_nonneg_left hDR (abs_nonneg (f x))
    nlinarith
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hN
  nlinarith [sq_nonneg (‖fderiv ℝ f x‖-C*|f x|),sq_abs (f x),mul_pow C |f x| 2]

/-- A compact C¹ LSI on any probability measure extends to the natural
finite-mass/finite-energy C¹ class, without a separate entropy hypothesis. -/
theorem density_logSobolev_of_compact {μ : Measure E} [IsProbabilityMeasure μ] {A : ℝ}
    (hcompact : ∀ v : E → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      weightEntropy μ (fun x => v x^2) ≤ A*(∫ x, ‖fderiv ℝ v x‖^2 ∂μ))
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 μ)
    (hdf2 : MemLp (fderiv ℝ f) 2 μ) :
    Integrable (fun x => f x^2 * Real.log (f x^2)) μ ∧
      weightEntropy μ (fun x => f x^2) ≤ A*(∫ x, ‖fderiv ℝ f x‖^2 ∂μ) := by
  let χ := fun n : ℕ => (radialSmoothCutoff ((n:ℝ)+1) : E → ℝ)
  let fn := fun n : ℕ => fun x : E => χ n x*f x
  have hc (n : ℕ) : ContDiff ℝ 1 (fn n) :=
    ((radialSmoothCutoff_contDiff (E:=E) (show 0 < (n:ℝ)+1 by positivity)).of_le (by simp)).mul hf
  have hs (n : ℕ) : HasCompactSupport (fn n) :=
    (radialSmoothCutoff_hasCompactSupport (show 0 < (n:ℝ)+1 by positivity)).mul_right
  have hft (x : E) : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    exact (cutoff_pointwise_eventually f x).mono (fun n hn => hn.eq_of_nhds.symm)
  have hm : Tendsto (fun n => ∫ x, fn n x^2 ∂μ) atTop (𝓝 (∫ x, f x^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => f x^2)
      (fun n => ((hc n).continuous.pow 2).aestronglyMeasurable) hf2.integrable_sq
    · intro n
      filter_upwards with x
      change ‖fn n x^2‖ ≤ f x^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hχ := radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x
      have hχ' : (χ n x)^2 ≤ 1 := by dsimp [χ]; nlinarith [hχ.1,hχ.2]
      exact (mul_pow _ _ _).trans_le (by simpa using mul_le_mul_of_nonneg_right hχ' (sq_nonneg (f x)))
    · exact Eventually.of_forall (fun x => (hft x).pow 2)
  obtain ⟨C,hC,hCb⟩ := radialSmoothCutoff_fderiv_bound (E:=E)
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hdf2.aestronglyMeasurable).mp hdf2
  have he : Tendsto (fun n => ∫ x, ‖fderiv ℝ (fn n) x‖^2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => 2*‖fderiv ℝ f x‖^2 + 2*C^2*(f x)^2)
      (fun n => (((hc n).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable)
      ((hi.const_mul 2).add (hf2.integrable_sq.const_mul (2*C^2)))
    · intro n
      filter_upwards with x
      change ‖‖fderiv ℝ (fn n) x‖^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact cutoff_squared_energy_le (hf.differentiable one_ne_zero)
        (le_add_of_nonneg_left (Nat.cast_nonneg n)) hC.le (hCb _ (by positivity)) x
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [cutoff_pointwise_eventually f x] with n hn
      change ‖fderiv ℝ f x‖^2 = ‖fderiv ℝ (fn n) x‖^2
      rw [hn.fderiv_eq]
  let ψ := fun a : ℝ => a*Real.log a
  let g := fun x => ψ (f x^2)+1
  let gn := fun n x => ψ (fn n x^2)+1
  let z := ∫ x, f x^2 ∂μ
  let zn := fun n => ∫ x, fn n x^2 ∂μ
  let L := fun n => A*(∫ x, ‖fderiv ℝ (fn n) x‖^2 ∂μ)+ψ (zn n)+1
  have hψ : Continuous ψ := Real.continuous_mul_log
  have hg : Continuous g := (hψ.comp (hf.continuous.pow 2)).add continuous_const
  have hgn (n : ℕ) : Continuous (gn n) := (hψ.comp ((hc n).continuous.pow 2)).add continuous_const
  have hIψ (n : ℕ) : Integrable (fun x => ψ (fn n x^2)) μ := by
    have h := (hψ.comp ((hc n).continuous.pow 2))
    refine h.integrable_of_hasCompactSupport ((hs n).mono ?_)
    intro x hx
    contrapose! hx
    simp [Function.mem_support] at hx
    simp [Function.mem_support,ψ,hx]
  have hsum (n : ℕ) : (∫ x, gn n x ∂μ) = (∫ x, ψ (fn n x^2) ∂μ)+1 := by
    rw [show gn n = fun x => ψ (fn n x^2)+1 by rfl,integral_add (hIψ n) (integrable_const _),integral_const]
    simp
  have hL (n : ℕ) : (∫ x, gn n x ∂μ) ≤ L n := by
    rw [hsum]
    have hh := hcompact (fn n) (hc n) (hs n)
    change (∫ x, ψ (fn n x^2) ∂μ) - ψ (zn n) ≤ _ at hh
    dsimp only [L]
    linarith
  have hψ₀ (a : ℝ) (h : 0 ≤ a) : 0 ≤ ψ a+1 := by
    have h' := Real.self_sub_one_le_mul_log h
    dsimp [ψ]
    linarith
  obtain ⟨hIg,hineq⟩ := fatou_of_integral_bounds hg.measurable
    (fun n => (hIψ n).add (integrable_const _))
    (fun n => (hgn n).measurable)
    (fun x => hψ₀ _ (sq_nonneg _)) (fun n x => hψ₀ _ (sq_nonneg _))
    (fun x => (hψ.continuousAt.tendsto.comp ((hft x).pow 2)).add_const 1)
    (((tendsto_const_nhds.mul he).add (hψ.continuousAt.tendsto.comp hm)).add_const 1) hL
  have hIf : Integrable (fun x => ψ (f x^2)) μ := by
    refine (hIg.sub (integrable_const (1:ℝ))).congr (Eventually.of_forall fun x => ?_)
    change (ψ (f x^2)+1)-1 = ψ (f x^2)
    ring
  change (∫ x, ψ (f x^2)+1 ∂μ) ≤ _ at hineq
  rw [integral_add hIf (integrable_const _),integral_const] at hineq
  simp only [probReal_univ,smul_eq_mul,one_mul] at hineq
  refine ⟨hIf,?_⟩
  change (∫ x, ψ (f x^2) ∂μ) - ψ z ≤ _
  dsimp only [z]
  linarith

/-- Actual C¹ finite-energy test for a strongly log-concave C¹,¹ Gibbs law. -/
theorem gibbs_density_logSobolev_C1 {V f : E → ℝ} [Nontrivial E]
    {m : ℝ} {B : ℝ≥0} (hm : 0 < m) (hmB : m ≤ (B:ℝ))
    (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 (gibbs V))
    (hdf2 : MemLp (fderiv ℝ f) 2 (gibbs V))
    (hV : Differentiable ℝ V) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV4 : MemLp (id : E → E) 4 (gibbs V)) :
    Integrable (fun x => f x^2 * Real.log (f x^2)) (gibbs V) ∧
      weightEntropy (gibbs V) (fun x => f x^2) ≤
        (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs V)) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  exact density_logSobolev_of_compact (fun _ hv hs =>
    compact_gibbs_logSobolev_C1 hm hmB hv hs hV hBV hsc hIV hV4) hf hf2 hdf2

end
end ColdStartV13.GibbsDensityLogSobolev
