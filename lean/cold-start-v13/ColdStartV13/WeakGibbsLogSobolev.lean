
import ColdStartV13.WeightedSobolevDensity
import ColdStartV13.GibbsSquareRootLogSobolev
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The genuine lower-curvature Gibbs LSI on the distributional weighted W¹,² domain. -/
namespace ColdStartV13.WeakGibbsLogSobolev

open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open ColdStartV13.SobolevConvolutionL2 ColdStartV13.WeakSquareRootMollifier
open ColdStartV13.WeightedCompactSobolev ColdStartV13.WeightedSobolevDensity
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsMode
open ColdStartV13.GibbsLowerCurvatureLogSobolev ColdStartV13.GibbsSquareRootLogSobolev
open ColdStartV13.WeightedGibbsEntropy
open scoped ENNReal Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integral_sq_norm_eq_Lp_two {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {f : E → F} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖hf.toLp f‖^2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [Lp.norm_toLp,← ENNReal.toReal_pow,← energy_eq_eLpNorm_two hf.aestronglyMeasurable]
  unfold energy
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg (‖f x‖))]
  rw [ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => sq_nonneg _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem square_integral_tendsto {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {f : E → F} {g : ℕ → E → F}
    (hf : MemLp f 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => g n x-f x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖g n x‖^2 ∂μ) atTop (𝓝 (∫ x, ‖f x‖^2 ∂μ)) := by
  let : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hf).2 ht
  simp_rw [integral_sq_norm_eq_Lp_two hf,fun n => integral_sq_norm_eq_Lp_two (hg n)]
  exact hL.norm.pow 2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem fatou_ae {μ : Measure E} {g : E → ℝ} {gn : ℕ → E → ℝ}
    {L : ℕ → ℝ} {c : ℝ} (hg : AEStronglyMeasurable g μ) (hI : ∀ n, Integrable (gn n) μ)
    (hgn : ∀ n, Measurable (gn n)) (hg₀ : ∀ x, 0 ≤ g x) (hgn₀ : ∀ n x, 0 ≤ gn n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hL : Tendsto L atTop (𝓝 c)) (hb : ∀ n, (∫ x, gn n x ∂μ) ≤ L n) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ c := by
  have hgc : (fun x => liminf (fun n => ENNReal.ofReal (gn n x)) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (g x)) := ht.mono fun x hx =>
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq
  have hfa := lintegral_liminf_le (μ:=μ) (u:= (atTop : Filter ℕ))
    (f:=fun n x => ENNReal.ofReal (gn n x)) (fun n => (hgn n).ennreal_ofReal)
  rw [lintegral_congr_ae hgc] at hfa
  have hB : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal c := by
    apply hfa.trans
    have hk : Tendsto (fun n => ENNReal.ofReal (L n)) atTop (𝓝 (ENNReal.ofReal c)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
    rw [← hk.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall (hgn₀ n))]
      exact ENNReal.ofReal_le_ofReal (hb n))
  have hIg : Integrable g μ := ⟨hg,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg₀)).2 (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hc : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds hL
    (Eventually.of_forall fun n => (integral_nonneg (hgn₀ n)).trans (hb n))
  rw [← ofReal_integral_eq_lintegral_ofReal hIg (Eventually.of_forall hg₀)] at hB
  exact ⟨hIg,(ENNReal.ofReal_le_ofReal_iff hc).mp hB⟩

/-- Entropy and Fisher inequality for the true distributional weak
derivative relative to a continuous, merely lower-curved Gibbs reference. -/
theorem gibbs_weak_density_logSobolev [Nontrivial E] {W f : E → ℝ}
    {D : E → E →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hsc : StrongConvexOn univ m W) (hD : HasWeakFDeriv f D)
    (hf2 : MemLp f 2 (gibbs W)) (hD2 : MemLp D 2 (gibbs W)) :
    Integrable (fun x => f x^2 * Real.log (f x^2)) (gibbs W) ∧
    weightEntropy (gibbs W) (fun x => f x^2) ≤ (2/m)*(∫ x, ‖D x‖^2 ∂(gibbs W)) := by
  let q := gibbs W
  obtain ⟨y,hy⟩ := exists_strongConvexMode hm hW hsc
  have hi := gibbs_integrable_of_mode hm hsc hW y hy
  let : IsProbabilityMeasure q := gibbs_probability hi
  let w : E → ℝ := fun x => Real.exp (-W x)/(∫ z, Real.exp (-W z))
  have hq : q = weightedHaar w := rfl
  have hw : Continuous w := hW.neg.rexp.div_const _
  have hw0 (x : E) : 0 < w x := div_pos (Real.exp_pos _) (integral_exp_pos hi)
  have hex (n : ℕ) := weak_smooth_approx hw hw0 hD
    (hq ▸ hf2) (hq ▸ hD2) (ε := (1/2:ℝ)^n) (by positivity)
  choose g hg hgs hg0 hfg hDg using hex
  simp only [← hq] at hfg hDg
  have hgLp (n : ℕ) : MemLp (g n) 2 q :=
    (hg n).continuous.memLp_of_hasCompactSupport (hgs n)
  have hDgLp (n : ℕ) : MemLp (fderiv ℝ (g n)) 2 q :=
    ((hg n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport ((hgs n).fderiv ℝ)
  have hε0 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/2:ℝ)^n)) atTop (𝓝 0) := by
    have ht₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    have ht₂ : Tendsto ENNReal.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℝ≥0∞)) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ)).tendsto
    exact ht₂.comp ht₁
  have hf0 : Tendsto (fun n => eLpNorm (fun x => g n x-f x) 2 q) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε0 (fun _ => zero_le) hfg
  have hD0 : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (g n) x-D x) 2 q) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε0 (fun _ => zero_le) hDg
  obtain ⟨a,ha,hAE⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hf0).exists_seq_tendsto_ae
  let ψ : ℝ → ℝ := fun x => x*Real.log x
  let z := ∫ x, f x^2 ∂q
  let zn := fun n => ∫ x, g (a n) x^2 ∂q
  let e := ∫ x, ‖D x‖^2 ∂q
  let en := fun n => ∫ x, ‖fderiv ℝ (g (a n)) x‖^2 ∂q
  let H := fun x => ψ (f x^2)+1
  let Hn := fun n x => ψ (g (a n) x^2)+1
  let L := fun n => (2/m)*en n+ψ (zn n)+1
  have hψ : Continuous ψ := Real.continuous_mul_log
  have htm : Tendsto zn atTop (𝓝 z) := by
    unfold zn z
    have hT := (square_integral_tendsto hf2 hgLp hf0).comp ha.tendsto_atTop
    change Tendsto (fun n => ∫ x, ‖g (a n) x‖^2 ∂q) atTop (𝓝 (∫ x, ‖f x‖^2 ∂q)) at hT
    simpa only [Real.norm_eq_abs,sq_abs] using hT
  have hte : Tendsto en atTop (𝓝 e) := (square_integral_tendsto hD2 hDgLp hD0).comp ha.tendsto_atTop
  have hH : AEStronglyMeasurable H q :=
    (hψ.comp_aestronglyMeasurable (hf2.aestronglyMeasurable.pow 2)).add aestronglyMeasurable_const
  have hHn (n : ℕ) : Continuous (Hn n) :=
    (hψ.comp ((hg (a n)).continuous.pow 2)).add continuous_const
  have hIψ (n : ℕ) : Integrable (fun x => ψ (g (a n) x^2)) q := by
    refine (hψ.comp ((hg (a n)).continuous.pow 2)).integrable_of_hasCompactSupport
      ((hgs (a n)).mono ?_)
    intro x hx
    contrapose! hx
    simp [Function.mem_support,ψ] at hx ⊢
    rw [hx]
    simp
  have hL (n : ℕ) : (∫ x, Hn n x ∂q) ≤ L n := by
    have hh := compact_gibbs_logSobolev_lowerOnly hm hW hsc ((hg (a n)).of_le (by simp)) (hgs (a n))
    change (∫ x, ψ (g (a n) x^2) ∂q)-ψ (zn n) ≤ (2/m)*en n at hh
    change (∫ x, ψ (g (a n) x^2)+1 ∂q) ≤ L n
    rw [integral_add (hIψ n) (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul]
    dsimp only [L]
    linarith
  have hpos (a : ℝ) (ha : 0 ≤ a) : 0 ≤ ψ a+1 := by
    have h := Real.self_sub_one_le_mul_log ha
    dsimp [ψ]
    linarith
  obtain ⟨hIH,hLe⟩ := fatou_ae hH (fun n => (hIψ n).add (integrable_const _))
    (fun n => (hHn n).measurable) (fun x => hpos _ (sq_nonneg _))
    (fun n x => hpos _ (sq_nonneg _))
    (hAE.mono fun x hx => (hψ.continuousAt.tendsto.comp (hx.pow 2)).add_const 1)
    (((tendsto_const_nhds.mul hte).add (hψ.continuousAt.tendsto.comp htm)).add_const 1) hL
  have hI : Integrable (fun x => ψ (f x^2)) q := by
    refine (hIH.sub (integrable_const (1:ℝ))).congr (Eventually.of_forall fun x => ?_)
    change (ψ (f x^2)+1)-1 = ψ (f x^2)
    ring
  change (∫ x, ψ (f x^2)+1 ∂q) ≤ (2/m)*e+ψ z+1 at hLe
  rw [integral_add hI (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul] at hLe
  refine ⟨hI,?_⟩
  change (∫ x, ψ (f x^2) ∂q)-ψ z ≤ (2/m)*e
  linarith

end
end ColdStartV13.WeakGibbsLogSobolev
