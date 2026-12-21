import ColdStartV13.WeightedGibbsEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Compact test-function LSI by a positive density floor

The relative entropy proof is applied to an actual Gibbs law with
likelihood proportional to f²+ε. Its energy, after multiplying by the
normalizer, is at most four times the Dirichlet integral of f.
-/

namespace ColdStartV13.CompactGibbsLogSobolev

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.WeightedGibbsEntropy
open ColdStartV13.FisherZeroGibbs
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def flooredSquare (f : E → ℝ) (ε : ℝ) (x : E) : ℝ := f x^2+ε

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem floor_pos (f : E → ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 < flooredSquare f ε x := by unfold flooredSquare; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem log_floor_fderiv {f : E → ℝ} (hf : Differentiable ℝ f)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (fun x => Real.log (flooredSquare f ε x)) x =
      (2*f x/flooredSquare f ε x) • fderiv ℝ f x := by
  have hd := (((hf x).hasFDerivAt.mul (hf x).hasFDerivAt).add_const ε)
  change HasFDerivAt (fun y => f y*f y+ε) _ x at hd
  have hdf : HasFDerivAt (flooredSquare f ε) ((2*f x) • fderiv ℝ f x) x := by
    rw [show flooredSquare f ε = fun y => f y*f y+ε by funext y; simp only [flooredSquare,pow_two]]
    convert hd using 1
    ext e
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  rw [(hdf.log (floor_pos f hε x).ne').fderiv,smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_floor_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (fun x => Real.log (flooredSquare f ε x)) := by
  apply ContDiff.log _ fun x => (floor_pos f hε x).ne'
  unfold flooredSquare
  exact (hf.pow 2).add contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem log_floor_fderiv_lipschitz {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ (fun x => Real.log (flooredSquare f ε x))) := by
  let g := fun x => Real.log (flooredSquare f ε x)
  let g₀ := fun x => g x-Real.log ε
  have hg := log_floor_contDiff hf hε
  have hg₀ : HasCompactSupport g₀ := by
    apply hs.mono
    intro x hx
    by_contra! hn
    have hz : f x = 0 := by simpa only [Function.mem_support,not_not] using hn
    exact hx (by unfold g₀ g flooredSquare; simp [hz])
  have he : fderiv ℝ g = fderiv ℝ g₀ := funext fun x => (fderiv_sub_const _).symm
  have hCg₀ : ContDiff ℝ 2 g₀ := hg.sub contDiff_const
  have hH := ((hCg₀.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuous
  obtain ⟨C,hC⟩ := hH.bounded_above_of_compact_support
    ((hg₀.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ))
  let L : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0)⟩
  refine ⟨L,?_⟩
  change LipschitzWith L (fderiv ℝ g)
  rw [he]
  exact lipschitzWith_of_nnnorm_fderiv_le
    (hCg₀.fderiv_right (m:=1) (by norm_num)).differentiable_one (fun x => hC x)

theorem compact_floored_entropy_le {V f : E → ℝ} [Nontrivial E]
    {m ε : ℝ} {B : ℝ≥0} (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hε : 0 < ε)
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hV : Differentiable ℝ V) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV4 : MemLp (id : E → E) 4 (gibbs V)) :
    weightEntropy (gibbs V) (flooredSquare f ε) ≤
      (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs V)) := by
  let μ := gibbs V
  let : IsProbabilityMeasure μ := gibbs_probability hIV
  let w := flooredSquare f ε
  let ell := fun x => Real.log (w x)
  let U := fun x => V x-ell x
  let p := gibbs U
  let Z := ∫ x, w x ∂μ
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hs
  have hw (x : E) : w x ∈ Icc ε (M^2+ε) := by
    constructor
    · change ε ≤ f x^2+ε
      exact le_add_of_nonneg_left (sq_nonneg _)
    · have hM' : (f x)^2 ≤ M^2 := by
        have h := pow_le_pow_left₀ (norm_nonneg (f x)) (hM x) 2
        rwa [Real.norm_eq_abs,sq_abs] at h
      exact add_le_add hM' le_rfl
  have hCw : Continuous w := (hf.pow 2).continuous.add continuous_const
  obtain ⟨hIU,hUeq⟩ := bounded_weight_gibbs_eq hV.continuous hCw.measurable hIV hε hw
  change p = μ.tilted ell at hUeq
  obtain ⟨hP,hK,hEnt⟩ := bounded_weight_tilt_facts μ hCw.measurable hε hw
  rw [← hUeq] at hP hK hEnt
  let : IsProbabilityMeasure p := hP
  have hp4 : MemLp (id : E → E) 4 p := hUeq ▸ bounded_weight_tilt_memLp_four μ hV4 hCw.measurable hε hw
  have hq2 : MemLp (id : E → E) 2 μ := hV4.mono_exponent (by norm_num)
  have hEll := log_floor_contDiff hf hε
  have hDu : Differentiable ℝ U := hV.sub (hEll.differentiable (by norm_num))
  obtain ⟨L,hL⟩ := log_floor_fderiv_lipschitz hf hs hε
  have hUlip : LipschitzWith (B+L) (fderiv ℝ U) := by
    have hEl : Differentiable ℝ ell := hEll.differentiable (by norm_num)
    have hEq : fderiv ℝ U = fderiv ℝ V-fderiv ℝ ell := by
      funext x
      unfold U
      exact fderiv_fun_sub (hV x) (hEl x)
    rw [hEq]
    exact hBV.sub hL
  have hLSI := gaussian_gibbs_logSobolev_C11 hm hmB hDu hV hUlip hBV hsc hIU hIV hp4 hq2 hK
  have hfd : (fun y => V y-U y) = ell := by funext x; unfold U; ring
  rw [hfd] at hLSI
  change (klDiv p μ).toReal ≤ _ at hLSI
  have hZ : 0 < Z := by
    have hex : (fun x => Real.exp (ell x)) = w := funext fun x => Real.exp_log (floor_pos f hε x)
    have hI : Integrable (fun x => Real.exp (ell x)) μ := by
      rw [hex]
      exact Integrable.of_bound hCw.aestronglyMeasurable (M^2+ε)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (floor_pos f hε x).le]; exact (hw x).2)
    change 0 < ∫ x, w x ∂μ
    rw [← hex]
    exact integral_exp_pos hI
  have he : (∫ x, ‖fderiv ℝ ell x‖^2 ∂p) =
      (∫ x, w x*‖fderiv ℝ ell x‖^2 ∂μ)/Z := by
    rw [hUeq,integral_tilted,← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (Real.exp (ell x)/(∫ y, Real.exp (ell y) ∂μ)) • ‖fderiv ℝ ell x‖^2 = _
    have hex : (fun x => Real.exp (ell x)) = w := funext fun x => Real.exp_log (floor_pos f hε x)
    rw [congrFun hex x,hex,smul_eq_mul]
    change w x/Z*‖fderiv ℝ ell x‖^2 = _
    ring
  rw [he] at hLSI
  have hInt : Integrable (fun x => ‖fderiv ℝ f x‖^2) μ := by
    have hc := (hf.fderiv_right (m:=1) (by norm_num)).continuous
    obtain ⟨D,hD⟩ := hc.bounded_above_of_compact_support (hs.fderiv (𝕜:=ℝ))
    refine Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable (D^2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hD x) 2)
  have hB (x : E) : w x*‖fderiv ℝ ell x‖^2 ≤ 4*‖fderiv ℝ f x‖^2 := by
    have hz : 0 < w x := floor_pos f hε x
    change w x*‖fderiv ℝ (fun x => Real.log (flooredSquare f ε x)) x‖^2 ≤ _
    rw [log_floor_fderiv (hf.differentiable (by norm_num)) hε,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    change w x*((2*f x/w x)^2*‖fderiv ℝ f x‖^2) ≤ _
    have hfW : f x^2 ≤ w x := le_add_of_nonneg_right hε.le
    have hpa := mul_le_mul_of_nonneg_right hfW (show 0 ≤ 4*‖fderiv ℝ f x‖^2 by positivity)
    apply (mul_le_mul_iff_of_pos_right hz).mp
    convert hpa using 1
    · field_simp [hz.ne']; ring
    · ring
  have hEllI : Integrable (fun x => w x*‖fderiv ℝ ell x‖^2) μ := by
    have ch := (hEll.fderiv_right (m:=1) (by norm_num)).continuous
    refine (hInt.const_mul 4).mono' (hCw.mul (ch.norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (floor_pos f hε x).le (sq_nonneg _))]
    exact hB x
  have hIntB := integral_mono hEllI (hInt.const_mul 4) hB
  rw [integral_const_mul] at hIntB
  have hh := mul_le_mul_of_nonneg_left hLSI hZ.le
  change Z*(klDiv p μ).toReal ≤ _ at hh
  rw [hEnt] at hh
  have hEq : Z*((∫ x, w x*‖fderiv ℝ ell x‖^2 ∂μ)/Z/(2*m)) =
      (∫ x, w x*‖fderiv ℝ ell x‖^2 ∂μ)/(2*m) := by field_simp [hZ.ne']
  rw [hEq] at hh
  exact hh.trans ((div_le_div_of_nonneg_right hIntB (by positivity)).trans_eq (by ring))


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compact_weightEntropy_floor_limit (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun n : ℕ => weightEntropy μ (flooredSquare f ((n:ℝ)+1)⁻¹)) atTop
      (𝓝 (weightEntropy μ (fun x => f x^2))) := by
  let ε := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have hε₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨M,hM⟩ := hf.bounded_above_of_compact_support hs
  have hw (n : ℕ) (x : E) : flooredSquare f (ε n) x ∈ Icc (0:ℝ) (M^2+1) := by
    constructor
    · unfold flooredSquare; have := hε n; positivity
    · unfold flooredSquare
      have h := pow_le_pow_left₀ (norm_nonneg (f x)) (hM x) 2
      rw [Real.norm_eq_abs,sq_abs] at h
      exact add_le_add h (hε1 n)
  let ψ := fun a : ℝ => a*Real.log a
  have hc : Continuous ψ := Real.continuous_mul_log
  have hK : IsCompact ((fun a => ‖ψ a‖) '' Icc (0:ℝ) (M^2+1)) :=
    isCompact_Icc.image hc.norm
  obtain ⟨K,hK⟩ := hK.bddAbove
  have ht (x : E) : Tendsto (fun n : ℕ => flooredSquare f (ε n) x) atTop (𝓝 (f x^2)) := by
    simpa only [flooredSquare,add_zero] using (tendsto_const_nhds (x:=f x^2)).add hε₀
  have hm := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n => flooredSquare f (ε n)) (f:=fun x => f x^2) (fun _ => M^2+1)
    (fun n => ((hf.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hw n x).1]
      exact (hw n x).2)
    (Eventually.of_forall ht)
  have hψ := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n x => ψ (flooredSquare f (ε n) x)) (f:=fun x => ψ (f x^2)) (fun _ => K)
    (fun n => (hc.comp ((hf.pow 2).add continuous_const)).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun x => hK ⟨_,hw n x,rfl⟩)
    (Eventually.of_forall fun x => hc.continuousAt.tendsto.comp (ht x))
  exact hψ.sub (hc.continuousAt.tendsto.comp hm)

theorem compact_gibbs_logSobolev_C2 {V f : E → ℝ} [Nontrivial E]
    {m : ℝ} {B : ℝ≥0} (hm : 0 < m) (hmB : m ≤ (B:ℝ))
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hV : Differentiable ℝ V) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV4 : MemLp (id : E → E) 4 (gibbs V)) :
    weightEntropy (gibbs V) (fun x => f x^2) ≤
      (2/m)*(∫ x, ‖fderiv ℝ f x‖^2 ∂(gibbs V)) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  exact le_of_tendsto_of_tendsto (compact_weightEntropy_floor_limit (gibbs V) hf.continuous hs)
    tendsto_const_nhds (Eventually.of_forall fun n =>
      compact_floored_entropy_le hm hmB (show 0 < ((n:ℝ)+1)⁻¹ by positivity)
        hf hs hV hBV hsc hIV hV4)

end
end ColdStartV13.CompactGibbsLogSobolev
