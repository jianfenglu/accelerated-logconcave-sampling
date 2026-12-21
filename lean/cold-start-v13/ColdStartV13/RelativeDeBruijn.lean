import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative de Bruijn on a smooth, integrable heat-flow domain

V13 Eq. (ct-heat), time derivative component. For two positive smooth
densities satisfying the two classical heat PDEs, dominated differentiation
and directional integration by parts yield the relative Fisher dissipation.
The interface states the analytic domains (not the identity being proved).
Showing Gaussian convolution meets these domains under the manuscript's
initial conditions, particularly at the initial time, is separate.
-/

namespace ColdStartV13.RelativeDeBruijn

open MeasureTheory InformationTheory InnerProductSpace Filter
open scoped Topology Laplacian ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Spatial relative log-density derivative. -/
def logRatio (p q : E → ℝ) (x : E) : ℝ := Real.log (p x) - Real.log (q x)

def oneMinusRatio (p q : E → ℝ) (x : E) : ℝ := 1 - p x / q x

/-- Entropy density including the mass correction for finite measures. -/
def entropyDensity (p q : E → ℝ) (x : E) : ℝ := p x * logRatio p q x - p x + q x

def fisherDensity (p q : E → ℝ) (x : E) : ℝ := p x * ‖fderiv ℝ (logRatio p q) x‖ ^ 2

def directional (f : E → ℝ) (v : E) (x : E) : ℝ := fderiv ℝ f x v

/-- The three standard integrability premises for integration by parts in
a fixed direction, applied to the test `f` and a first derivative of `g`. -/
structure DirectionDomain (μ : Measure E) (f g : E → ℝ) (v : E) : Prop where
  derivative_test : Integrable (fun x => directional f v x * directional g v x) μ
  derivative_density : Integrable (fun x => f x * directional (directional g v) v x) μ
  boundary : Integrable (fun x => f x * directional g v x) μ

omit [FiniteDimensional ℝ E] in
/-- For compactly supported tests, the three IBP domains follow from
ordinary spatial smoothness. The density factor need not be compactly
supported. -/
theorem DirectionDomain.of_hasCompactSupport (μ : Measure E) [μ.IsAddHaarMeasure]
    {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g)
    (hfcs : HasCompactSupport f) (v : E) : DirectionDomain μ f g v := by
  have df : Continuous (directional f v) :=
    ((hf.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const)
  have dg1 := hg.fderiv_right (m:=1) (by norm_num)
  have dg : Continuous (directional g v) := dg1.continuous.clm_apply continuous_const
  have ddg : Continuous (directional (directional g v) v) := by
    have hd : ContDiff ℝ 1 (directional g v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp dg1
    exact (hd.fderiv_right (m:=0) (by norm_num)).continuous.clm_apply continuous_const
  have hf'cs : HasCompactSupport (directional f v) := hfcs.fderiv_apply ℝ v
  exact ⟨(df.mul dg).integrable_of_hasCompactSupport hf'cs.mul_right,
    (hf.continuous.mul ddg).integrable_of_hasCompactSupport hfcs.mul_right,
    (hf.continuous.mul dg).integrable_of_hasCompactSupport hfcs.mul_right⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem logRatio_fderiv (p q : E → ℝ) (x : E) {v : E}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hpp : 0 < p x) (hqp : 0 < q x) :
    directional (logRatio p q) v x = directional p v x / p x - directional q v x / q x := by
  have h := (hp.hasFDerivAt.log hpp.ne').sub (hq.hasFDerivAt.log hqp.ne')
  change HasFDerivAt (logRatio p q) _ x at h
  simp only [directional, h.fderiv, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem oneMinusRatio_fderiv (p q : E → ℝ) (x : E) {v : E}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hpp : 0 < p x) (hqp : 0 < q x) :
    directional (oneMinusRatio p q) v x = -(p x / q x) * directional (logRatio p q) v x := by
  have he : ∀ᶠ z in 𝓝 x, Real.exp (logRatio p q z) = p z/q z := by
    have hpz := hp.continuousAt.eventually (lt_mem_nhds hpp)
    have hqz := hq.continuousAt.eventually (lt_mem_nhds hqp)
    filter_upwards [hpz, hqz] with z hpz hqz
    simp [logRatio, Real.exp_sub, Real.exp_log hpz, Real.exp_log hqz]
  have hl : DifferentiableAt ℝ (logRatio p q) x :=
    (hp.log hpp.ne').sub (hq.log hqp.ne')
  have hh := (hasFDerivAt_const (1 : ℝ) x).sub hl.hasFDerivAt.exp
  have hc : (fun z => (1 : ℝ) - Real.exp (logRatio p q z)) =ᶠ[𝓝 x] oneMinusRatio p q :=
    he.mono (fun z hz => by simp [oneMinusRatio, hz])
  rw [directional, (hh.congr_of_eventuallyEq hc.symm).fderiv]
  simp only [zero_sub, neg_apply, smul_apply, smul_eq_mul, he.self_of_nhds, directional]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_differentiable {g : E → ℝ} (hg : ContDiff ℝ 2 g) (v : E) :
    Differentiable ℝ (directional g v) := by
  exact ((ContinuousLinearMap.apply ℝ ℝ v).differentiable.comp
    (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_directional {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x v : E) :
    directional (directional g v) v x = fderiv ℝ (fderiv ℝ g) x v v := by
  have hz := (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one x
  have H := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hz.hasFDerivAt
  change HasFDerivAt (directional g v) _ x at H
  exact congrFun (congrArg DFunLike.coe H.fderiv) v

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (x : E) :
    (Δ g) x = ∑ i, directional (directional g (b i)) (b i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  simp only [directional_directional hg, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem squared_sum_directions {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) : (∑ i, directional f (b i) x ^ 2) = ‖fderiv ℝ f x‖ ^ 2 := by
  let v := (toDual ℝ E).symm (fderiv ℝ f x)
  have h (i : ι) : directional f (b i) x = inner ℝ v (b i) :=
    toDual_symm_apply.symm
  simp_rw [h, b.sum_sq_inner_left, v, LinearIsometryEquiv.norm_map]

private theorem spatial_ibp {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → ℝ}
    (hf : Differentiable ℝ f) (hg : ContDiff ℝ 2 g)
    (hD : ∀ i, DirectionDomain μ f g (b i)) :
    Integrable (fun x => f x * (Δ g) x) μ ∧
    Integrable (fun x => ∑ i, directional f (b i) x * directional g (b i) x) μ ∧
    (∫ x, f x * (Δ g) x ∂μ) =
      -(∫ x, ∑ i, directional f (b i) x * directional g (b i) x ∂μ) := by
  classical
  simp_rw [laplacian_sum b hg, Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (hD i).derivative_density),
    integrable_finsetSum _ (fun i _ => (hD i).derivative_test), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hD i).derivative_density),
    integral_finsetSum _ (fun i _ => (hD i).derivative_test), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hD i).derivative_test
      (hD i).derivative_density (hD i).boundary (fun x _ => hf x)
      (fun x _ => directional_differentiable hg (b i) x)

/-- The spatial dissipation identity, with only the explicitly needed
integrability of the two pairs of test/density terms. -/
theorem relative_entropy_spatial {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p q : E → ℝ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hDP : ∀ i, DirectionDomain μ (logRatio p q) p (b i))
    (hDQ : ∀ i, DirectionDomain μ (oneMinusRatio p q) q (b i)) :
    Integrable (fisherDensity p q) μ ∧
      (∫ x, logRatio p q x * (Δ p) x + oneMinusRatio p q x * (Δ q) x ∂μ) =
        -(∫ x, fisherDensity p q x ∂μ) := by
  classical
  have hpd := hp.differentiable (by norm_num)
  have hqd := hq.differentiable (by norm_num)
  have hlog : Differentiable ℝ (logRatio p q) :=
    (hpd.log fun x => (hpp x).ne').sub (hqd.log fun x => (hqp x).ne')
  have hrat : Differentiable ℝ (oneMinusRatio p q) := by
    have he : (fun x => (1:ℝ) - p x * (q x)⁻¹) = oneMinusRatio p q := by
      funext x
      rw [oneMinusRatio, div_eq_mul_inv]
    exact he ▸ (differentiable_const (𝕜:=ℝ) (1 : ℝ)).sub
      (hpd.mul (hqd.inv fun x => (hqp x).ne'))
  obtain ⟨a₁, a₂, h₁⟩ := spatial_ibp b μ hlog hp hDP
  obtain ⟨b₁, b₂, h₂⟩ := spatial_ibp b μ hrat hq hDQ
  have hpoint (x : E) (i : ι) : directional (logRatio p q) (b i) x * directional p (b i) x +
      directional (oneMinusRatio p q) (b i) x * directional q (b i) x =
      p x * directional (logRatio p q) (b i) x ^ 2 := by
    rw [oneMinusRatio_fderiv p q x (hpd x) (hqd x) (hpp x) (hqp x)]
    simp only [logRatio_fderiv p q x (hpd x) (hqd x) (hpp x) (hqp x)]
    field_simp [(hpp x).ne', (hqp x).ne']
    ring
  have hh : (fun x => (∑ i, directional (logRatio p q) (b i) x * directional p (b i) x) +
      (∑ i, directional (oneMinusRatio p q) (b i) x * directional q (b i) x)) =
      fisherDensity p q := by
    funext x
    rw [← Finset.sum_add_distrib]
    simp_rw [hpoint, ← Finset.mul_sum, squared_sum_directions, fisherDensity]
  exact ⟨hh ▸ a₂.add b₂, by
    rw [integral_add a₁ b₁, h₁, h₂, ← neg_add, ← integral_add a₂ b₂, hh]⟩

def entropyTangent (p q : E → ℝ) (x : E) : ℝ :=
  (logRatio p q x * (Δ p) x + oneMinusRatio p q x * (Δ q) x)/2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem entropyDensity_deriv {p q : ℝ → E → ℝ} {t a b : ℝ} {x : E}
    (hp : HasDerivAt (p · x) a t) (hq : HasDerivAt (q · x) b t)
    (hpp : 0 < p t x) (hqp : 0 < q t x) :
    HasDerivAt (fun t => entropyDensity (p t) (q t) x)
      (logRatio (p t) (q t) x * a + oneMinusRatio (p t) (q t) x * b) t := by
  have hlog : HasDerivAt (fun t => logRatio (p t) (q t) x) (a/p t x-b/q t x) t :=
    (hp.log hpp.ne').sub (hq.log hqp.ne')
  convert ((hp.mul hlog).sub hp).add hq using 1
  · rfl
  · unfold oneMinusRatio
    field_simp [hpp.ne', hqp.ne']
    ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {p : E → ℝ} (hp : ContDiff ℝ 2 p) : Continuous (Δ p) := by
  have hc := ((hp.fderiv_right (m:=1) (by norm_num)).fderiv_right
    (m:=0) (by norm_num)).continuous
  simp_rw [show (Δ p) = fun x => ∑ i, directional (directional p (b i)) (b i) x
    from funext (laplacian_sum b hp), directional_directional hp]
  exact continuous_finsetSum _ (fun _ _ => (hc.clm_apply continuous_const).clm_apply continuous_const)

/-- Heat entropy differentiated at a time in a smooth, integrable
heat-flow domain. Domination is on the explicit PDE derivative of the
spatial integrand, not an assumption on the derivative of its integral. -/
theorem relative_deBruijn {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p q : ℝ → E → ℝ) {t : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hp : ∀ u ∈ s, ContDiff ℝ 2 (p u)) (hq : ∀ u ∈ s, ContDiff ℝ 2 (q u))
    (hpp : ∀ u ∈ s, ∀ x, 0 < p u x) (hqp : ∀ u ∈ s, ∀ x, 0 < q u x)
    (heatP : ∀ u ∈ s, ∀ x, HasDerivAt (p · x) ((Δ (p u)) x/2) u)
    (heatQ : ∀ u ∈ s, ∀ x, HasDerivAt (q · x) ((Δ (q u)) x/2) u)
    (h0 : Integrable (entropyDensity (p t) (q t)) μ)
    {bound : E → ℝ} (hbound : Integrable bound μ)
    (hdom : ∀ᵐ x ∂μ, ∀ u ∈ s, ‖entropyTangent (p u) (q u) x‖ ≤ bound x)
    (hDP : ∀ i, DirectionDomain μ (logRatio (p t) (q t)) (p t) (b i))
    (hDQ : ∀ i, DirectionDomain μ (oneMinusRatio (p t) (q t)) (q t) (b i)) :
    Integrable (fisherDensity (p t) (q t)) μ ∧
      HasDerivAt (fun u => ∫ x, entropyDensity (p u) (q u) x ∂μ)
        (-(∫ x, fisherDensity (p t) (q t) x ∂μ)/2) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hl (u : ℝ) (hu : u ∈ s) : Continuous (logRatio (p u) (q u)) :=
    ((hp u hu).continuous.log fun x => (hpp u hu x).ne').sub
      ((hq u hu).continuous.log fun x => (hqp u hu x).ne')
  have hrat (u : ℝ) (hu : u ∈ s) : Continuous (oneMinusRatio (p u) (q u)) :=
    continuous_const.sub ((hp u hu).continuous.div (hq u hu).continuous
      fun x => (hqp u hu x).ne')
  have hm : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (entropyDensity (p u) (q u)) μ := by
    refine Filter.mem_of_superset hs (fun u hu => ?_)
    exact ((((hp u hu).continuous.mul (hl u hu)).sub
      (hp u hu).continuous).add (hq u hu).continuous).aestronglyMeasurable
  have htan : Continuous (entropyTangent (p t) (q t)) :=
    (((hl t ht).mul (continuous_laplacian b (hp t ht))).add
      ((hrat t ht).mul (continuous_laplacian b (hq t ht)))).div_const 2
  have hDiff : ∀ᵐ x ∂μ, ∀ u ∈ s,
      HasDerivAt (fun v => entropyDensity (p v) (q v) x) (entropyTangent (p u) (q u) x) u := by
    refine Filter.Eventually.of_forall fun x u hu => ?_
    convert entropyDensity_deriv (heatP u hu x) (heatQ u hu x) (hpp u hu x) (hqp u hu x) using 1
    unfold entropyTangent
    ring
  obtain ⟨_, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm h0
    htan.aestronglyMeasurable hdom hbound hDiff
  obtain ⟨hI, hsp⟩ := relative_entropy_spatial b μ (p t) (q t)
    (hp t ht) (hq t ht) (hpp t ht) (hqp t ht) hDP hDQ
  refine ⟨hI, ?_⟩
  change HasDerivAt _ (∫ x, (logRatio (p t) (q t) x * (Δ (p t)) x +
    oneMinusRatio (p t) (q t) x * (Δ (q t)) x)/2 ∂μ) t at hD
  rw [integral_div, hsp] at hD
  exact hD

def densityLaw (μ : Measure E) (p : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (p x))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Canonical finite-measure KL for positive densities. The equality uses
the actual Radon–Nikodym derivative and remains valid even before requiring
normalization to unit mass. -/
theorem klDiv_densityLaw_lintegral (μ : Measure E) (p q : E → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hip : Integrable p μ) (hiq : Integrable q μ) :
    klDiv (densityLaw μ p) (densityLaw μ q) = ∫⁻ x, ENNReal.ofReal (entropyDensity p q x) ∂μ := by
  let P := densityLaw μ p
  let Q := densityLaw μ q
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (q x)
  let g : E → ℝ≥0∞ := fun x => ENNReal.ofReal (p x / q x)
  have hf : Measurable f := hq.measurable.ennreal_ofReal
  have hg : Measurable g := (hp.measurable.div hq.measurable).ennreal_ofReal
  have hfP : IsFiniteMeasure P := isFiniteMeasure_withDensity
    (by rw [← ofReal_integral_eq_lintegral_ofReal hip
      (Filter.Eventually.of_forall fun x => (hpp x).le)]; exact ENNReal.ofReal_ne_top)
  have hfQ : IsFiniteMeasure Q := isFiniteMeasure_withDensity
    (by rw [← ofReal_integral_eq_lintegral_ofReal hiq
      (Filter.Eventually.of_forall fun x => (hqp x).le)]; exact ENNReal.ofReal_ne_top)
  have hqg : Q.withDensity g = P := by
    change (μ.withDensity f).withDensity g = _
    rw [← withDensity_mul μ hf hg]
    unfold P densityLaw
    congr 1
    funext x
    change f x * g x = _
    dsimp only [f, g]
    rw [← ENNReal.ofReal_mul (hqp x).le]
    congr 1
    field_simp [(hqp x).ne']
  have hac : P ≪ Q := by
    rw [← hqg]
    exact withDensity_absolutelyContinuous _ _
  have hrn := Measure.rnDeriv_withDensity Q hg
  rw [hqg] at hrn
  change klDiv P Q = _
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have he : (fun x => ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal)) =ᵐ[Q]
      (fun x => ENNReal.ofReal (klFun ((g x).toReal))) :=
    hrn.mono fun x hx => by
      change ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) =
        ENNReal.ofReal (klFun ((g x).toReal))
      rw [hx]
  rw [lintegral_congr_ae he]
  change (∫⁻ x, ENNReal.ofReal (klFun ((g x).toReal)) ∂(μ.withDensity f)) = _
  have hm : Measurable (fun x => ENNReal.ofReal (klFun (g x).toReal)) :=
    (measurable_klFun.comp hg.ennreal_toReal).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul μ hf hm]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, f, g, ENNReal.toReal_ofReal (div_pos (hpp x) (hqp x)).le]
  rw [← ENNReal.ofReal_mul (hqp x).le]
  congr 1
  simp only [klFun_apply, Real.log_div (hpp x).ne' (hqp x).ne', entropyDensity, logRatio]
  field_simp [(hqp x).ne']
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] in
private theorem entropyDensity_nonneg (p q : E → ℝ) (x : E)
    (hpp : 0 < p x) (hqp : 0 < q x) : 0 ≤ entropyDensity p q x := by
  have he : entropyDensity p q x = q x * klFun (p x/q x) := by
    simp only [entropyDensity, logRatio, klFun_apply, Real.log_div hpp.ne' hqp.ne']
    field_simp [hqp.ne']
    ring
  rw [he]
  exact mul_nonneg hqp.le (klFun_nonneg (div_pos hpp hqp).le)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem klDiv_densityLaw (μ : Measure E) (p q : E → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hip : Integrable p μ) (hiq : Integrable q μ) :
    (klDiv (densityLaw μ p) (densityLaw μ q)).toReal = ∫ x, entropyDensity p q x ∂μ := by
  rw [klDiv_densityLaw_lintegral μ p q hp hq hpp hqp hip hiq]
  refine (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => entropyDensity_nonneg p q x (hpp x) (hqp x)) ?_).symm
  exact (((hp.mul ((hp.log (fun x => (hpp x).ne')).sub
    (hq.log (fun x => (hqp x).ne')))).sub hp).add hq).aestronglyMeasurable

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- If the entropy density is integrable, the real KL in the
differentiation theorem is not the totalized value at infinity. -/
theorem klDiv_densityLaw_finite (μ : Measure E) (p q : E → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpp : ∀ x, 0 < p x) (hqp : ∀ x, 0 < q x)
    (hip : Integrable p μ) (hiq : Integrable q μ) (h0 : Integrable (entropyDensity p q) μ) :
    klDiv (densityLaw μ p) (densityLaw μ q) ≠ ⊤ := by
  rw [klDiv_densityLaw_lintegral μ p q hp hq hpp hqp hip hiq, ←
    ofReal_integral_eq_lintegral_ofReal h0
      (Filter.Eventually.of_forall fun x => entropyDensity_nonneg p q x (hpp x) (hqp x))]
  exact ENNReal.ofReal_ne_top

/-- Relative KL of the actual finite measures with the heat-evolving
densities. For normalized initial densities and mass-preserving heat
flows these are the manuscript's two probability laws. -/
theorem relative_deBruijn_kl {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p q : ℝ → E → ℝ) {t : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hp : ∀ u ∈ s, ContDiff ℝ 2 (p u)) (hq : ∀ u ∈ s, ContDiff ℝ 2 (q u))
    (hpp : ∀ u ∈ s, ∀ x, 0 < p u x) (hqp : ∀ u ∈ s, ∀ x, 0 < q u x)
    (hip : ∀ u ∈ s, Integrable (p u) μ) (hiq : ∀ u ∈ s, Integrable (q u) μ)
    (heatP : ∀ u ∈ s, ∀ x, HasDerivAt (p · x) ((Δ (p u)) x/2) u)
    (heatQ : ∀ u ∈ s, ∀ x, HasDerivAt (q · x) ((Δ (q u)) x/2) u)
    (h0 : Integrable (entropyDensity (p t) (q t)) μ)
    {bound : E → ℝ} (hbound : Integrable bound μ)
    (hdom : ∀ᵐ x ∂μ, ∀ u ∈ s, ‖entropyTangent (p u) (q u) x‖ ≤ bound x)
    (hDP : ∀ i, DirectionDomain μ (logRatio (p t) (q t)) (p t) (b i))
    (hDQ : ∀ i, DirectionDomain μ (oneMinusRatio (p t) (q t)) (q t) (b i)) :
    Integrable (fisherDensity (p t) (q t)) μ ∧
      HasDerivAt (fun u => (klDiv (densityLaw μ (p u)) (densityLaw μ (q u))).toReal)
        (-(∫ x, fisherDensity (p t) (q t) x ∂μ)/2) t := by
  obtain ⟨hI, hD⟩ := relative_deBruijn b μ p q hs hp hq hpp hqp heatP heatQ h0 hbound hdom hDP hDQ
  have hEq : (fun u => (klDiv (densityLaw μ (p u)) (densityLaw μ (q u))).toReal) =ᶠ[𝓝 t]
      (fun u => ∫ x, entropyDensity (p u) (q u) x ∂μ) :=
    Filter.mem_of_superset hs (fun u hu => klDiv_densityLaw μ (p u) (q u)
      (hp u hu).continuous (hq u hu).continuous (hpp u hu) (hqp u hu) (hip u hu) (hiq u hu))
  exact ⟨hI, hD.congr_of_eventuallyEq hEq⟩

/-- The exact time-integrated relative de Bruijn identity on a closed
time interval within an open smooth heat-flow domain. The only remaining
time-integration premise is interval integrability of the finite Fisher
integral as a function of time. -/
theorem relative_deBruijn_kl_integrated {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (p q : ℝ → E → ℝ) (a c : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hac : Set.uIcc a c ⊆ s)
    (hp : ∀ u ∈ s, ContDiff ℝ 2 (p u)) (hq : ∀ u ∈ s, ContDiff ℝ 2 (q u))
    (hpp : ∀ u ∈ s, ∀ x, 0 < p u x) (hqp : ∀ u ∈ s, ∀ x, 0 < q u x)
    (hip : ∀ u ∈ s, Integrable (p u) μ) (hiq : ∀ u ∈ s, Integrable (q u) μ)
    (heatP : ∀ u ∈ s, ∀ x, HasDerivAt (p · x) ((Δ (p u)) x/2) u)
    (heatQ : ∀ u ∈ s, ∀ x, HasDerivAt (q · x) ((Δ (q u)) x/2) u)
    (h0 : ∀ u ∈ s, Integrable (entropyDensity (p u) (q u)) μ)
    {bound : E → ℝ} (hbound : Integrable bound μ)
    (hdom : ∀ᵐ x ∂μ, ∀ u ∈ s, ‖entropyTangent (p u) (q u) x‖ ≤ bound x)
    (hDP : ∀ u ∈ s, ∀ i, DirectionDomain μ (logRatio (p u) (q u)) (p u) (b i))
    (hDQ : ∀ u ∈ s, ∀ i, DirectionDomain μ (oneMinusRatio (p u) (q u)) (q u) (b i))
    (hF : IntervalIntegrable (fun u => ∫ x, fisherDensity (p u) (q u) x ∂μ) volume a c) :
    (klDiv (densityLaw μ (p a)) (densityLaw μ (q a))).toReal -
      (klDiv (densityLaw μ (p c)) (densityLaw μ (q c))).toReal =
      (∫ u in a..c, (∫ x, fisherDensity (p u) (q u) x ∂μ)) / 2 := by
  have hDiff : ∀ u ∈ Set.uIcc a c,
      HasDerivAt (fun u => (klDiv (densityLaw μ (p u)) (densityLaw μ (q u))).toReal)
        (-(∫ x, fisherDensity (p u) (q u) x ∂μ)/2) u := by
    intro u hu
    have hu' := hac hu
    exact (relative_deBruijn_kl b μ p q (hs.mem_nhds hu') hp hq hpp hqp hip hiq
      heatP heatQ (h0 u hu') hbound hdom (hDP u hu') (hDQ u hu')).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff (hF.neg.div_const 2)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg] at hi
  linarith only [hi]

end
end ColdStartV13.RelativeDeBruijn
