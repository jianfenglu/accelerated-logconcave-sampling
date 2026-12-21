import Lean
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.V13PosteriorForce
import AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities.GlobalWeightedResolventCoercivity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Hessian-weighted Gibbs Bochner test pairing

Unlike the upstream scalar spectral-gap consumer, retain the full Hessian
energy. The compact and cutoff limits only need a bounded linear pairing
against a fixed L² test field, not a variable matrix inverse.

The compact approximation and cutoff transfer adapt portions of Samplinglib's
`CompactWeightedPoissonCoercivity` and `GlobalWeightedResolventCoercivity`,
revision 9af99ffa3ff281d016cd5ecac34ba4512ec144dd, Apache-2.0.
License, attribution and third-party notices are included in
`vendor/samplinglib-gibbs`. These adapters retain the full anisotropic
pairing in place of the original scalar coercivity; upstream sources are
unmodified by this file.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped Topology RealInnerProductSpace ContDiff NNReal
namespace ColdStartV13.BLPairEnergy
open AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus
open ColdStartV13.GibbsCurvature

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem memLp_sqrt {μ : Measure E} {F : E → ℝ}
    (hf : Integrable F μ) (hn : ∀ x, 0 ≤ F x) :
    MemLp (fun x => Real.sqrt (F x)) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 ?_
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hn _)]
  exact hf

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem sqrtEnergy_pairing {μ : Measure E} (T G : Lp E 2 μ) {K J : E → ℝ}
    (hK : Integrable K μ) (hJ : Integrable J μ)
    (hKn : ∀ x, 0 ≤ K x) (hJn : ∀ x, 0 ≤ J x)
    (hpoint : ∀ᵐ x ∂μ, (inner ℝ (T x) (G x))^2 ≤ K x * J x) :
    ‖inner ℝ T G‖ ≤ Real.sqrt (∫ x, K x ∂μ) * Real.sqrt (∫ x, J x ∂μ) := by
  let k := fun x => Real.sqrt (K x)
  let j := fun x => Real.sqrt (J x)
  have hk : MemLp k 2 μ := memLp_sqrt hK hKn
  have hj : MemLp j 2 μ := memLp_sqrt hJ hJn
  have hpair : Integrable (fun x => inner ℝ (T x) (G x)) μ :=
    L2.integrable_inner T G
  have hb : ∀ᵐ x ∂μ, ‖inner ℝ (T x) (G x)‖ ≤ k x * j x := by
    filter_upwards [hpoint] with x hx
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [k, j]; positivity)).mp
    simpa only [Real.norm_eq_abs, sq_abs, k, j, mul_pow,
      Real.sq_sqrt (hKn x), Real.sq_sqrt (hJn x)] using hx
  have hHolder : ∫ x, k x * j x ∂μ ≤
      Real.sqrt (∫ x, K x ∂μ) * Real.sqrt (∫ x, J x ∂μ) := by
    have hc : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hk' : MemLp k (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact hk
    have hj' : MemLp j (ENNReal.ofReal (2 : ℝ)) μ := by norm_num; exact hj
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
      (Eventually.of_forall fun x => Real.sqrt_nonneg (K x))
      (Eventually.of_forall fun x => Real.sqrt_nonneg (J x)) hk' hj'
    have hck (x : E) : (k x)^(2:ℝ) = K x := by
      norm_num [k, Real.sq_sqrt (hKn x)]
    have hcj (x : E) : (j x)^(2:ℝ) = J x := by
      norm_num [j, Real.sq_sqrt (hJn x)]
    change (∫ x, k x * j x ∂μ) ≤
      (∫ x, (k x)^(2:ℝ) ∂μ)^(1/2:ℝ) * (∫ x, (j x)^(2:ℝ) ∂μ)^(1/2:ℝ) at hh
    simpa only [hck, hcj, Real.sqrt_eq_rpow] using hh
  rw [L2.inner_def]
  calc
    _ ≤ ∫ x, ‖inner ℝ (T x) (G x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, k x * j x ∂μ := integral_mono_ae hpair.norm (hk.integrable_mul hj) hb
    _ ≤ _ := hHolder

/-- The genuine Hessian weighted gradient energy, before replacing
the pointwise Hessian by its smallest uniform eigenvalue. -/
theorem compact_weighted_energy (W f : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hi : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let μ := gibbs W
    let G := gradient f
    let A := fun x => inner ℝ (gradient W x) (G x) - Laplacian.laplacian f x
    Integrable (fun x => fderiv ℝ (fderiv ℝ W) x (G x) (G x)) μ ∧
    (∫ x, fderiv ℝ (fderiv ℝ W) x (G x) (G x) ∂μ) ≤ ∫ x, (A x)^2 ∂μ := by
  obtain ⟨_, _, _, hcurv, hident, _⟩ := WeightedBochner.integrated_bochner_identity W f hW hf hc
  let J := fun x => fderiv ℝ (fderiv ℝ W) x (gradient f x) (gradient f x)
  let A := fun x => inner ℝ (gradient W x) (gradient f x) - Laplacian.laplacian f x
  change Integrable J (gibbs W) ∧ (∫ x, J x ∂(gibbs W)) ≤ ∫ x, (A x)^2 ∂(gibbs W)
  have hnorm (Z : E → ℝ) : (∫ x, Z x ∂(gibbs W)) =
      (∫ x, Real.exp (-W x) * Z x) / partition W := by
    rw [gibbs, integral_tilted, ← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp (-W x) / partition W * Z x = _
    ring
  refine ⟨(integrable_tilted_iff hi J).2 hcurv, ?_⟩
  rw [hnorm, hnorm]
  apply div_le_div_of_nonneg_right _ (partition_pos hW.continuous hi).le
  have he (x : E) : (A x)^2 =
      (Laplacian.laplacian f x - inner ℝ (gradient W x) (gradient f x))^2 := by
    dsimp only [A]
    ring
  simp_rw [he, hident]
  exact le_add_of_nonneg_left (integral_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem square_norm_eq_integral {μ : Measure E} (A : E → ℝ) (hA : MemLp A 2 μ) :
    ‖hA.toLp A‖^2 = ∫ x, (A x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA.coeFn_toLp] with x hx
  rw [hx]
  exact (sq (A x)).symm

/-- Hessian-weighted pairing for one compact C∞ gradient.  The right hand
side is the generator residual norm times the fixed sqrt test energy. -/
theorem compact_gradient_pairing (W f : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hi : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hWn : ∀ x u, 0 ≤ fderiv ℝ (fderiv ℝ W) x u u) :
    let μ := gibbs W
    let G := gradient f
    let A := fun x => inner ℝ (gradient W x) (G x) - Laplacian.laplacian f x
    ∀ (hG : MemLp G 2 μ) (hA : MemLp A 2 μ) (T : Lp E 2 μ) (K : E → ℝ),
    Integrable K μ → (∀ x, 0 ≤ K x) →
    (∀ᵐ x ∂μ, ∀ u : E, (inner ℝ (T x) u)^2 ≤ K x * fderiv ℝ (fderiv ℝ W) x u u) →
    ‖inner ℝ T (hG.toLp G)‖ ≤ Real.sqrt (∫ x, K x ∂μ) * ‖hA.toLp A‖ := by
  intro μ G A hG hA T K hK hKn hpoint
  obtain ⟨hI, hgen⟩ := compact_weighted_energy W f hW hi hf hc
  let J := fun x => fderiv ℝ (fderiv ℝ W) x (G x) (G x)
  have h := sqrtEnergy_pairing T (hG.toLp G) hK (J := J) hI hKn
    (fun x => hWn x (G x)) (by
      filter_upwards [hpoint, hG.coeFn_toLp] with x hx hGx
      rw [hGx]
      exact hx (G x))
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt (∫ x, (A x)^2 ∂μ) := Real.sqrt_le_sqrt hgen
    _ = _ := by rw [← square_norm_eq_integral A hA, Real.sqrt_sq (norm_nonneg _)]

/- These pinned imports use ordinary Lean proof objects from the exact audited
   Samplinglib revision. They avoid duplicating the private Sobolev and cutoff
   proofs; their inferred types are checked at each use. Kernel declarations
   are neither added nor modified by this elaborator. -/
open Lean Elab Term Meta in
local elab "gibbs_pin%" part:ident "." proof:ident : term => do
  let mod := `AutoSamplingTheory.TechnicalLemmas.FunctionalInequalities ++ part.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

open TemperedDistribution Laplacian
open scoped SchwartzMap

/-- The compact weighted pairing passes to weak Poisson data using the
actual simultaneous smooth approximation and the same canonical tilt. -/
theorem compact_weak_weighted_pairing
    (W : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hWn : ∀ x a, 0 ≤ fderiv ℝ (fderiv ℝ W) x a a)
    (v F : E → ℝ) (G : E → E) (K : Set E) (hK : IsCompact K)
    (hv : tsupport v ⊆ K) (hF : tsupport F ⊆ K) (hG : tsupport G ⊆ K)
    (hv2 : MemLp v 2 volume) (hF2 : MemLp F 2 volume) (hG2 : MemLp G 2 volume)
    (hd : ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ a : E,
      Integrable (fun x => ψ x * inner ℝ (G x) a) volume ∧
      Integrable (fun x => v x * fderiv ℝ ψ x a) volume ∧
      (∫ x, ψ x * inner ℝ (G x) a) = -∫ x, v x * fderiv ℝ ψ x a)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      Integrable (fun x => v x * Laplacian.laplacian ψ x) volume ∧
      Integrable (fun x => F x * ψ x) volume ∧
      (∫ x, v x * Laplacian.laplacian ψ x) = ∫ x, F x * ψ x) :
    let μ := gibbs W
    let A := fun x => inner ℝ (gradient W x) (G x) - F x
    ∃ hGq : MemLp G 2 μ, ∃ hAq : MemLp A 2 μ,
      ∀ (T : Lp E 2 μ) (k : E → ℝ), Integrable k μ → (∀ x, 0 ≤ k x) →
      (∀ᵐ x ∂μ, ∀ u : E, (inner ℝ (T x) u)^2 ≤ k x * fderiv ℝ (fderiv ℝ W) x u u) →
      ‖inner ℝ T (hGq.toLp G)‖ ≤ Real.sqrt (∫ x, k x ∂μ) * ‖hAq.toLp A‖ := by
  let μ := gibbs W
  let : IsProbabilityMeasure μ := gibbs_probability hI
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K',hK',φ,hφs,_,hφG,hφgrad,hφF⟩ :=
    CompactPoissonSmoothGraph.compact_weak_poisson_smooth_graph_approximation
      v F G K hK hv hF hG hv2 hF2 hG2 hd hweak
  let Kbar := K ∪ K'
  have hKb : IsCompact Kbar := hK.union hK'
  obtain ⟨c,hc,hdom⟩ := (gibbs_pin% CompactWeightedPoissonCoercivity . compact_weight_bound)
    W hW.continuous Kbar hKb
  obtain ⟨M,hM,hMb⟩ := (gibbs_pin% CompactWeightedPoissonCoercivity . compact_drift_bound)
    W hW Kbar hKb
  have hFs : Function.support F ⊆ Kbar := (subset_tsupport F).trans (hF.trans Set.subset_union_left)
  have hGs : Function.support G ⊆ Kbar := (subset_tsupport G).trans (hG.trans Set.subset_union_left)
  have hpgs (n : ℕ) : Function.support (gradient (φ n : E → ℝ)) ⊆ Kbar :=
    ((gibbs_pin% CompactWeightedPoissonCoercivity . gradient_support) _).trans
      ((hφs n).trans Set.subset_union_right)
  have hpls (n : ℕ) : Function.support (Laplacian.laplacian (φ n : E → ℝ)) ⊆ Kbar :=
    ((gibbs_pin% CompactWeightedPoissonCoercivity . laplacian_support) _).trans
      ((hφs n).trans Set.subset_union_right)
  have hpl2 (n : ℕ) : MemLp (Laplacian.laplacian (φ n : E → ℝ)) 2 volume := by
    have he : ((Δ (φ n) : SchwartzMap E ℝ) : E → ℝ) =
        Laplacian.laplacian (φ n : E → ℝ) :=
      funext fun x => SchwartzMap.laplacian_apply (φ n) x
    exact he ▸ (Δ (φ n)).memLp 2 volume
  have hplT : Tendsto (fun n => (hpl2 n).toLp _) atTop (𝓝 (hF2.toLp F)) := by
    have he (n : ℕ) : (hpl2 n).toLp _ = (Δ (φ n)).toLp 2 volume := by
      apply Lp.ext
      filter_upwards [(hpl2 n).coeFn_toLp,(Δ (φ n)).coeFn_toLp 2 volume] with x hx hy
      rw [hx,hy,SchwartzMap.laplacian_apply]
    simpa only [he] using hφF
  obtain ⟨hGW,hpgW,hpgT⟩ :=
    (gibbs_pin% CompactWeightedPoissonCoercivity . compact_convergence)
      μ volume Kbar hKb.measurableSet c hc hdom
      G (fun n => gradient (φ n : E → ℝ)) hGs hpgs hG2 hφG hφgrad
  obtain ⟨hFW,hplW,hplWT⟩ :=
    (gibbs_pin% CompactWeightedPoissonCoercivity . compact_convergence)
      μ volume Kbar hKb.measurableSet c hc hdom
      F (fun n => Laplacian.laplacian (φ n : E → ℝ)) hFs hpls hF2 hpl2 hplT
  obtain ⟨hB,hBn,hBT⟩ :=
    (gibbs_pin% CompactWeightedPoissonCoercivity . drift_convergence)
      μ W hW Kbar M hM hMb
      G (fun n => gradient (φ n : E → ℝ)) hGs hpgs hGW hpgW hpgT
  have hAW := hB.sub hFW
  have hAn (n : ℕ) := (hBn n).sub (hplW n)
  have hAT : Tendsto (fun n => (hAn n).toLp _) atTop (𝓝 (hAW.toLp _)) := by
    change Tendsto (fun n => (hBn n).toLp _-(hplW n).toLp _) atTop (𝓝 (hB.toLp _-hFW.toLp _))
    exact hBT.sub hplWT
  refine ⟨hGW,hAW,?_⟩
  intro T k hk hkn hp
  have hl := ((tendsto_const_nhds (x := T)).inner (𝕜 := ℝ) hpgT).norm
  have hr := hAT.norm.const_mul (Real.sqrt (∫ x, k x ∂μ))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards with n
  apply compact_gradient_pairing W (φ n) hW hI ((φ n).smooth ⊤)
    (HasCompactSupport.of_support_subset_isCompact hK' ((subset_tsupport _).trans (hφs n)))
    hWn (hpgW n) (hAn n) T k hk hkn hp

/-- The Hessian-weighted bound for a genuine test pairing persists through the
globally expanding cutoffs of the same normalized weighted resolvent. -/
theorem global_pairing_from_localization [Nontrivial E]
    (W : E → ℝ) (hW : ContDiff ℝ 2 W)
    (hI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hl : ∀ x a, m*‖a‖^2 ≤ fderiv ℝ (fderiv ℝ W) x a a)
    (hu : ∀ x a, fderiv ℝ (fderiv ℝ W) x a a ≤ M*‖a‖^2)
    (u a : E → ℝ) (G : E → E)
    (hu2 : MemLp u 2 (gibbs W)) (ha2 : MemLp a 2 (gibbs W)) (hG2 : MemLp G 2 (gibbs W))
    (hlocal : ∀ χ : E → ℝ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      let v := fun x => χ x*u x
      let Gχ := fun x => χ x • G x+u x • gradient χ x
      let Fχ := fun x => χ x*(inner ℝ (gradient W x) (G x)-a x)+
        2*inner ℝ (gradient χ x) (G x)+u x*Laplacian.laplacian χ x
      MemLp v 2 volume ∧ MemLp Gχ 2 volume ∧ MemLp Fχ 2 volume ∧
      tsupport v ⊆ tsupport χ ∧ tsupport Gχ ⊆ tsupport χ ∧ tsupport Fχ ⊆ tsupport χ ∧
      (∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ b : E,
        Integrable (fun x => ψ x * inner ℝ (Gχ x) b) volume ∧
        Integrable (fun x => v x * fderiv ℝ ψ x b) volume ∧
        (∫ x, ψ x * inner ℝ (Gχ x) b) = -∫ x, v x * fderiv ℝ ψ x b) ∧
      ∀ ψ : E → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        Integrable (fun x => v x * Laplacian.laplacian ψ x) volume ∧
        Integrable (fun x => Fχ x * ψ x) volume ∧
        (∫ x, v x * Laplacian.laplacian ψ x) = ∫ x, Fχ x * ψ x)
    (T : Lp E 2 (gibbs W)) (k : E → ℝ) (hk : Integrable k (gibbs W)) (hkn : ∀ x, 0 ≤ k x)
    (hpair : ∀ᵐ x ∂(gibbs W), ∀ v : E,
      (inner ℝ (T x) v)^2 ≤ k x * fderiv ℝ (fderiv ℝ W) x v v) :
    ‖inner ℝ T (hG2.toLp G)‖ ≤ Real.sqrt (∫ x, k x ∂(gibbs W)) * ‖ha2.toLp a‖ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := gibbs W
  let χ := fun n : ℕ => (Cutoff.radialSmoothCutoff ((n:ℝ)+1) : E → ℝ)
  have hχ (n : ℕ) : ContDiff ℝ 2 (χ n) :=
    (Cutoff.radialSmoothCutoff_contDiff (by positivity : (0:ℝ)<(n:ℝ)+1)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hc (n : ℕ) : HasCompactSupport (χ n) := Cutoff.radialSmoothCutoff_hasCompactSupport
    (by positivity)
  obtain ⟨hCG,hCGt⟩ := (gibbs_pin% GlobalWeightedResolventCoercivity . actual_cutoff_function_convergence)
    μ G hG2
  obtain ⟨hCA,hCAt⟩ := (gibbs_pin% GlobalWeightedResolventCoercivity . actual_cutoff_function_convergence)
    μ a ha2
  obtain ⟨hGe,hAe,hAd,hGet,hAet,hAdt⟩ :=
    (gibbs_pin% GlobalWeightedResolventCoercivity . actual_cutoff_commutators)
      μ W hW m M hm hmM hl hu u G hu2 hG2
  let hGn := fun n => (hCG n).add (hGe n)
  let hAn := fun n => ((hCA n).sub (hAe n)).add (hAd n)
  have hGt : Tendsto (fun n => (hGn n).toLp _) atTop (𝓝 (hG2.toLp G)) := by
    change Tendsto (fun n => (hCG n).toLp _+(hGe n).toLp _) atTop (𝓝 (hG2.toLp G))
    simpa only [add_zero] using hCGt.add hGet
  have hAt : Tendsto (fun n => (hAn n).toLp _) atTop (𝓝 (ha2.toLp a)) := by
    change Tendsto (fun n => ((hCA n).toLp _-(hAe n).toLp _)+(hAd n).toLp _)
      atTop (𝓝 (ha2.toLp a))
    simpa only [sub_zero,add_zero] using (hCAt.sub hAet).add hAdt
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := T)).inner (𝕜 := ℝ) hGt).norm
    (hAt.norm.const_mul (Real.sqrt (∫ x, k x ∂μ)))
  filter_upwards with n
  obtain ⟨hv,hg,hF,hvs,hgs,hFs,hd,hp⟩ := hlocal (χ n) (hχ n) (hc n)
  have hWn (x v : E) : 0 ≤ fderiv ℝ (fderiv ℝ W) x v v :=
    (mul_nonneg hm.le (sq_nonneg _)).trans (hl x v)
  obtain ⟨hGW,hAW,hb⟩ := compact_weak_weighted_pairing W hW hI hWn _ _ _
    (tsupport (χ n)) (hc n) hvs hFs hgs hv hF hg hd hp
  have hGid : hGW.toLp _ = (hGn n).toLp _ := by
    apply Lp.ext
    filter_upwards [hGW.coeFn_toLp,(hGn n).coeFn_toLp] with x hx hy
    exact hx.trans hy.symm
  have hAid : hAW.toLp _ = (hAn n).toLp _ := by
    apply Lp.ext
    filter_upwards [hAW.coeFn_toLp,(hAn n).coeFn_toLp] with x hx hy
    rw [hx,hy]
    simp only [Pi.add_apply,Pi.sub_apply,inner_add_right,real_inner_smul_right,smul_eq_mul]
    ring
  have h := hb T k hk hkn hpair
  rwa [hGid,hAid] at h

/-- For a C¹ scalar test, any integrable pointwise bound on its gradient
pairing relative to the posterior Hessian gives an actual variance bound.
This derives the inequality from the genuine resolvent limit, not from a
hypothesized Brascamp–Lieb bound or a graph-core premise. -/
theorem gibbs_variance_le_pair_energy [Nontrivial E]
    (W f : E → ℝ) (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 1 f)
    (hI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
    (hlower : ∀ x a, m*‖a‖^2 ≤ fderiv ℝ (fderiv ℝ W) x a a)
    (hupper : ∀ x a, fderiv ℝ (fderiv ℝ W) x a a ≤ M*‖a‖^2) :
    let μ := (volume : Measure E).tilted (fun x => -W x)
    MemLp f 2 μ → MemLp (gradient f) 2 μ →
    ∀ k : E → ℝ, Integrable k μ → (∀ x, 0 ≤ k x) →
    (∀ᵐ x ∂μ, ∀ u : E, (inner ℝ (gradient f x) u)^2 ≤ k x * fderiv ℝ (fderiv ℝ W) x u u) →
    variance f μ ≤ ∫ x, k x ∂μ := by
  intro μ hp hq k hk hkn hpair
  let : IsProbabilityMeasure μ := gibbs_probability hI
  obtain ⟨D,_,hD,_,hgraph⟩ := WeightedGradient.compact_gradient_closable W (hW.of_le (by norm_num)) hI
  let c := ∫ x, f x ∂μ
  let g := fun x => f x-c
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_const
  have hgp : MemLp g 2 μ := hp.sub (memLp_const c)
  have hgrad : gradient g = gradient f := by
    funext x
    simp only [g,gradient,fderiv_sub_const]
  have hgq : MemLp (gradient g) 2 μ := hgrad ▸ hq
  have hgm : (∫ x, g x ∂μ) = 0 := by
    rw [integral_sub (hp.integrable (by norm_num)) (integrable_const c), integral_const]
    simp [c]
  obtain ⟨z,hz,hDz⟩ := (LinearPMap.mem_graph_iff D.closure).mp
    (WeightedC1GradientDomain.c1_in_closed_gradient μ D hD hgraph hg hgp hgq)
  let Z : Lp ℝ 2 μ := z.1
  have hzmean : (∫ x, Z x ∂μ) = 0 := by
    change (∫ x, (z.1 : Lp ℝ 2 μ) x ∂μ) = 0
    rw [hz]
    exact (integral_congr_ae hgp.coeFn_toLp).trans hgm
  let ε : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨_,u,hu,ht⟩ := CenteredGibbsResolventLimit.gibbs_centered_resolvent_sequence
    W (hW.of_le (by norm_num)) hI D hD hgraph Z hzmean ε hε hε0
  let S := Real.sqrt (∫ x, k x ∂μ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have htest : ∀ᵐ x ∂μ, ∀ v : E,
      (inner ℝ (D.closure z x) v)^2 ≤ k x * fderiv ℝ (fderiv ℝ W) x v v := by
    rw [hDz]
    filter_upwards [hpair,hgq.coeFn_toLp] with x hx hgx
    rw [hgx,hgrad]
    exact hx
  have hstep (n : ℕ) : ‖inner ℝ (D.closure z) (D.closure (u n))‖ ≤ S * ‖Z‖ := by
    obtain ⟨v,hv,_,_,_,_,_,_,_,hr,hcut⟩ :=
      GlobalWeightedResolventCoercivity.global_weak_resolvent_coercivity
        W hW hI (partition_pos hW.continuous hI) m M hm hmM hlower hupper
        μ rfl D hD hgraph (ε n) (hε n) Z
    obtain ⟨w,_,_,_,_,hwunique⟩ :=
      ClosedGraphResolvent.weak_resolvent D.closure hD.closure_isClosed (ε n) (hε n) Z
    have hid : u n = v := (hwunique (u n) (hu n).1).trans (hwunique v hv).symm
    rw [hid]
    let a := fun x => Z x - ε n*(v.1 : Lp ℝ 2 μ) x
    have ha : MemLp a 2 μ := (Lp.memLp Z).sub ((Lp.memLp (v.1 : Lp ℝ 2 μ)).const_mul (ε n))
    have haLp : ha.toLp a = Z - ε n • (v.1 : Lp ℝ 2 μ) := by
      apply Lp.ext
      filter_upwards [ha.coeFn_toLp,Lp.coeFn_sub Z (ε n • (v.1 : Lp ℝ 2 μ)),
        Lp.coeFn_smul (ε n) (v.1 : Lp ℝ 2 μ)] with x hx hy hs
      rw [hx,hy]
      change a x = _ - (ε n • (v.1 : Lp ℝ 2 μ)) x
      rw [hs]
      rfl
    have heq (x : E) : inner ℝ (gradient W x) (D.closure v x)-a x =
        ε n*(v.1 : Lp ℝ 2 μ) x+inner ℝ (gradient W x) (D.closure v x)-Z x := by
      dsimp only [a]
      ring
    have htestV := global_pairing_from_localization W hW hI m M hm hmM hlower hupper
      (fun x => (v.1 : Lp ℝ 2 μ) x) a (fun x => D.closure v x)
      (Lp.memLp (v.1 : Lp ℝ 2 μ)) ha (Lp.memLp (D.closure v))
      (by
        intro χ hχ hc
        dsimp only
        simp_rw [heq]
        exact hcut χ hχ hc) (D.closure z) k hk hkn htest
    have hG2 : MemLp (fun x => D.closure v x) 2 μ := Lp.memLp (D.closure v)
    have hGid : hG2.toLp (fun x => D.closure v x) = D.closure v := Lp.ext hG2.coeFn_toLp
    change ‖inner ℝ (D.closure z) (hG2.toLp _)‖ ≤ S * ‖ha.toLp a‖ at htestV
    rw [haLp, hGid] at htestV
    exact htestV.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr) hS)
  have hineq (n : ℕ) : ‖Z‖^2 ≤
      inner ℝ (ε n • ((u n).1 : Lp ℝ 2 μ)) Z + S*‖Z‖ := by
    have he := (hu n).1 z
    rw [real_inner_self_eq_norm_sq, ← real_inner_smul_left,
      real_inner_comm (D.closure z) (D.closure (u n))] at he
    rw [← he]
    gcongr
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hstep n)
  have hterm : Tendsto (fun n =>
      inner ℝ (ε n • ((u n).1 : Lp ℝ 2 μ)) Z + S*‖Z‖)
      atTop (𝓝 (S*‖Z‖)) := by
    simpa using
      (ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Z))).add_const
        (S*‖Z‖)
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hterm (Eventually.of_forall hineq)
  have hfin : ‖Z‖^2 ≤ ∫ x, k x ∂μ := by
    have hin : 0 ≤ ∫ x, k x ∂μ := integral_nonneg hkn
    by_cases hz0 : ‖Z‖ = 0
    · simpa only [hz0, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hin
    · have hzpos : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      have he := le_of_mul_le_mul_right (by simpa only [pow_two] using hlim) hzpos
      simpa only [S, Real.sq_sqrt hin] using
        ((sq_le_sq₀ (norm_nonneg _) hS).mpr he)
  change ‖(z.1 : Lp ℝ 2 μ)‖^2 ≤ _ at hfin
  rw [hz] at hfin
  change ‖hgp.toLp g‖^2 ≤ _ at hfin
  rw [square_norm_eq_integral g hgp] at hfin
  rw [variance_eq_integral hp.aemeasurable]
  exact hfin

open CurvatureBridge GaussianConvolution

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem psd_bilinear_sq
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u w, B u w = B w u)
    (hn : ∀ w, 0 ≤ B w w) (u v : E) :
    (B u v)^2 ≤ B u u * B v v := by
  have hd := discrim_le_zero (a := B v v) (b := 2*(B u v)) (c := B u u)
    (fun t => by
      have hh := hn (u+t • v)
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hs v u] at hh
      nlinarith only [hh])
  simp only [discrim] at hd
  nlinarith only [hd]

open Lean Elab Term Meta in
local elab "checked_curvature%" proof:ident : term => do
  let mod := `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

set_option maxHeartbeats 600000 in
/-- Exact force covariance inequality for a genuinely C² prior. The proof
uses a Hessian-weighted test with k(x) = β/(r⁻²+β) Hess F(x)[v,v], plus the
same Gaussian Gibbs integration-by-parts identity used in v13. This is a
direct anisotropic covariance bound, with no assumption about BL itself. -/
theorem smooth_force_variance {F : E → ℝ} {m β r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hF : ContDiff ℝ 2 F) (hH : HessianBounds F m β)
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) (y v : E) :
    let μ := gibbs F
    let q := posterior μ r y
    let b := fun x => fderiv ℝ F x v
    covariance b b q ≤ (β*r^2) * fderiv ℝ (fderiv ℝ (smoothedPotential μ r)) y v v := by
  cases subsingleton_or_nontrivial E with
  | inl hE =>
    let := hE
    rw [Subsingleton.elim v 0]
    simp [covariance]
  | inr hE =>
    let := hE
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
    let p : ℝ := (r^2)⁻¹
    have hp : 0 < p := inv_pos.mpr (sq_pos_of_pos hr)
    have hmβ : m ≤ β := by
      obtain ⟨w, hw⟩ := exists_ne (0:E)
      exact le_of_mul_le_mul_right ((hH 0 w).1.trans (hH 0 w).2)
        (sq_pos_of_pos (norm_pos_iff.mpr hw))
    have hβ : 0 < β := hm.trans_le hmβ
    let W : E → ℝ := (checked_curvature% tiltedPotential) F p y
    let q := posterior (gibbs F) r y
    let B := fderiv ℝ (fderiv ℝ F)
    let b := fun x => fderiv ℝ F x v
    have heq : q = (volume : Measure E).tilted (fun x => -W x) :=
      GaussianGibbsIBP.posterior_eq_gibbs_precision F hI r y
    have hW : ContDiff ℝ 2 W := (checked_curvature% tilted_contDiff) hF p y
    have hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E) :=
      (checked_curvature% tilted_integrable) hF hI hp.le y
    have hWB (x u : E) : fderiv ℝ (fderiv ℝ W) x u u = B x u u + p*‖u‖^2 := by
      rw [(checked_curvature% tilted_hessian) hF p y x u u, real_inner_self_eq_norm_sq]
    have hl (x u : E) : (m+p)*‖u‖^2 ≤ fderiv ℝ (fderiv ℝ W) x u u := by
      rw [hWB,add_mul]
      exact add_le_add (hH x u).1 le_rfl
    have hu (x u : E) : fderiv ℝ (fderiv ℝ W) x u u ≤ (β+p)*‖u‖^2 := by
      rw [hWB,add_mul]
      exact add_le_add (hH x u).2 le_rfl
    have hfLip : LipschitzWith (⟨β,hβ.le⟩ : ℝ≥0) (fderiv ℝ F) :=
      (checked_curvature% fderiv_lipschitz) hF hm.le hβ.le hH
    have hM := PosteriorMoments.posterior_moments (gibbs F) hF hfLip hr y
    let : IsProbabilityMeasure q := hM.probability
    have hb : ContDiff ℝ 1 b := (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hbD (x u : E) : inner ℝ (gradient b x) u = B x u v := by
      change (toDual ℝ E) (gradient b x) u = B x u v
      rw [toDual_gradient]
      have hd := ((hF.fderiv_right (m := 1) (by norm_num)).differentiable_one x).hasFDerivAt.clm_apply
        (hasFDerivAt_const v x)
      rw [hd.fderiv]
      simp [B]
    let A := ContinuousLinearMap.apply ℝ ℝ v
    have hbLip := A.lipschitzWith.comp hfLip
    have hbn (x : E) : ‖gradient b x‖ ≤ ‖A‖₊ * (⟨β,hβ.le⟩ : ℝ≥0) := by
      rw [← (toDual ℝ E).norm_map, toDual_gradient]
      exact norm_fderiv_le_of_lipschitz ℝ hbLip
    have hbGp : MemLp (gradient b) 2 q := MemLp.of_bound
      ((toDual ℝ E).symm.continuous.comp (hb.continuous_fderiv one_ne_zero)).aestronglyMeasurable
      _ (Eventually.of_forall hbn)
    let θ := β/(p+β)
    have hθ : 0 ≤ θ := by unfold θ; positivity
    let k := fun x => θ * B x v v
    have hkn (x : E) : 0 ≤ k x := mul_nonneg hθ
      ((mul_nonneg hm.le (sq_nonneg _)).trans (hH x v).1)
    have hk : Integrable k q := (hM.hessian_coordinate v v).const_mul θ
    have htest (x u : E) : (inner ℝ (gradient b x) u)^2 ≤ k x * fderiv ℝ (fderiv ℝ W) x u u := by
      have hqB : B x u u ≤ θ * fderiv ℝ (fderiv ℝ W) x u u := by
        rw [hWB, show θ * _ = β * (B x u u+p*‖u‖^2)/(p+β) by
          unfold θ; rw [div_mul_eq_mul_div]]
        apply (le_div_iff₀ (show 0 < p+β by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left (hH x u).2 hp.le]
      have hBn (w : E) : 0 ≤ B x w w := (mul_nonneg hm.le (sq_nonneg _)).trans (hH x w).1
      rw [hbD]
      calc
        _ ≤ B x u u * B x v v :=
          psd_bilinear_sq (B x) (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq hBn u v
        _ ≤ (θ * fderiv ℝ (fderiv ℝ W) x u u) * B x v v := mul_le_mul_of_nonneg_right hqB (hBn v)
        _ = _ := by dsimp only [k]; ring
    have hbL : MemLp b 2 q := hM.score_coordinate v
    have hbl : variance b q ≤ ∫ x, k x ∂q := by
      rw [heq]
      exact gibbs_variance_le_pair_energy W b hW hb hIW (m+p) (β+p) (add_pos hm hp)
        (by linarith only [hmβ]) hl hu (heq ▸ hbL) (heq ▸ hbGp) k (heq ▸ hk) hkn
        (Eventually.of_forall htest)
    have hcov : covariance b b q ≤ θ * (∫ x, B x v v ∂q) := by
      rw [covariance_self hbL.aemeasurable, ← integral_const_mul]
      exact hbl
    let H := fderiv ℝ (fderiv ℝ (smoothedPotential (gibbs F) r)) y v v
    have hid : H = (∫ x, B x v v ∂q) - covariance b b q :=
      PosteriorMoments.gibbs_hessian_eq_of_integrable hF hfLip hI hr y v v
    dsimp only [θ] at hcov
    rw [div_mul_eq_mul_div] at hcov
    have hbnd := (le_div_iff₀ (add_pos hp hβ)).mp hcov
    change covariance b b q ≤ (β*r^2)*H
    have hfinal : p*covariance b b q ≤ β*H := by
      linear_combination (norm := (ring_nf; exact le_rfl)) hbnd - β*hid
    have hd := mul_le_mul_of_nonneg_left hfinal (sq_nonneg r)
    have hp' : r^2*p = 1 := mul_inv_cancel₀ (sq_pos_of_pos hr).ne'
    simpa only [← mul_assoc, hp', one_mul, mul_comm β (r^2)] using hd

/-- The exact C² force estimate required by the manuscript's mollification. -/
theorem smoothForceEstimate {m β r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    V13PosteriorForce.SmoothForceEstimate (E := E) m β r :=
  fun V hV hH hI y v => smooth_force_variance (F := V) hm hr hV hH hI y v

/-- The force-covariance part of v13 Eq. (hessian) for the actual C¹,¹
scaled posterior. The derivative/moment and smooth approximation
obligations are all discharged in the named dependencies. -/
theorem v13_force_bound {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (y v : E) :
    let F := scaledPotential U a
    V13PosteriorForce.forceVariance F r y v ≤
      (a*r^2) * V13PosteriorForce.observationHessian F r y v :=
  V13PosteriorForce.v13_force_bound_of_smooth hk ha hr hsc hd hLip x₀ hmode
    (smoothForceEstimate (div_pos ha (zero_lt_one.trans_le hk)) hr) y v

end
end ColdStartV13.BLPairEnergy
