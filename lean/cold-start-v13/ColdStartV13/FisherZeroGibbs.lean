import ColdStartV13.FisherInitialProjection
import Mathlib.Analysis.Convex.Deriv

/-!
# One-sided time-zero Fisher bound for differentiable Gibbs pairs

Joint Gaussian tower identities and the radial conditional Stein
bound make the two noncommuting score errors vanish. The proof needs
Lipschitz scores for both priors, and monotonicity only for the
reference score. A separate approximation is needed for the full
nonsmooth-reference log-Sobolev theorem.
-/

namespace ColdStartV13.FisherZeroGibbs

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorScoreMean
open ColdStartV13.HeatPosteriorJointMoments ColdStartV13.FisherInitialProjection
open ColdStartV13.FisherHeatTime ColdStartV13.RelativeDeBruijn
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "lipschitzLp_checked%" : term => do
  let mod := `ColdStartV13.PosteriorMoments
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `lipschitz_memLp_of_id))

open Lean Elab Term Meta in
local elab "fisher_basis_norm%" : term => do
  let mod := `ColdStartV13.RelativeDeBruijn
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `squared_sum_directions))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem posterior_sqrt_eq (p : Measure E) {t : ℝ} (ht : 0 < t) (y : E) :
    GaussianConvolution.posterior p (Real.sqrt t) y = posterior p t y := by
  unfold posterior GaussianConvolution.posterior
  rw [Real.sq_sqrt ht.le]

private theorem heat_score2_uniform (p : Measure E) [IsProbabilityMeasure p]
    (hX : MemLp (id : E → E) 2 p) {V : E → ℝ} {B : ℝ≥0}
    (hBV : LipschitzWith B (fderiv ℝ V)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0:ℝ) 1,
      Integrable (fun y => ‖fderiv ℝ V y‖^2) (heatLaw p t) ∧
        (∫ y, ‖fderiv ℝ V y‖^2 ∂heatLaw p t) ≤ M := by
  let G := stdGaussian E
  let H := fun z : E×E => 3*(‖fderiv ℝ V (0:E)‖^2+(B:ℝ)^2*(‖z.1‖^2+‖z.2‖^2))
  have hG : MemLp (id : E → E) 2 G := IsGaussian.memLp_two_id
  have hXn := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hGn := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hH : Integrable H (p.prod G) :=
    ((integrable_const _).add (((hXn.comp_fst G).add (hGn.comp_snd p)).const_mul _)).const_mul _
  refine ⟨∫ z,H z ∂(p.prod G),integral_nonneg (fun z => by unfold H; positivity),?_⟩
  intro t ht
  let F := fun z : E×E => z.1+Real.sqrt t • z.2
  have hF : Measurable F := by unfold F; fun_prop
  have hsc : Measurable (fun y => ‖fderiv ℝ V y‖^2) := (hBV.continuous.norm.pow 2).measurable
  have hr : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht.2
  have hfbound (z : E×E) : ‖fderiv ℝ V (F z)‖^2 ≤ H z := by
    have hn : ‖F z‖ ≤ ‖z.1‖+‖z.2‖ := by
      unfold F
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hr) _
    have hm : ‖fderiv ℝ V (F z)‖ ≤ ‖fderiv ℝ V (0:E)‖+(B:ℝ)*‖z.1‖+(B:ℝ)*‖z.2‖ := by
      have h := hBV.norm_sub_le (F z) 0
      rw [sub_zero] at h
      have h' := norm_add_le (fderiv ℝ V (F z)-fderiv ℝ V 0) (fderiv ℝ V (0:E))
      rw [sub_add_cancel] at h'
      have hh := mul_le_mul_of_nonneg_left hn B.coe_nonneg
      nlinarith only [h,h',hh]
    have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
    unfold H
    nlinarith only [hh,sq_nonneg (‖fderiv ℝ V (0:E)‖-(B:ℝ)*‖z.1‖),
      sq_nonneg (‖fderiv ℝ V (0:E)‖-(B:ℝ)*‖z.2‖),sq_nonneg ((B:ℝ)*‖z.1‖-(B:ℝ)*‖z.2‖)]
  have hIi : Integrable (fun z => ‖fderiv ℝ V (F z)‖^2) (p.prod G) := by
    refine hH.mono' (hsc.comp hF).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hfbound z
  change Integrable _ ((p.prod G).map F) ∧ (∫ y, ‖fderiv ℝ V y‖^2 ∂((p.prod G).map F)) ≤ _
  exact ⟨(integrable_map_measure hsc.aestronglyMeasurable hF.aemeasurable).2 hIi,
    (integral_map hF.aemeasurable hsc.aestronglyMeasurable).trans_le (integral_mono hIi hH hfbound)⟩

private theorem initialProjection_tower {U V : E → ℝ} {A B : ℝ≥0}
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hX : MemLp (id : E → E) 2 (gibbs U))
    {t : ℝ} (ht : 0 < t) (e : E) :
    let p := gibbs U
    let J := fun y => ∫ x, inputScoreDiff U V e x^2 ∂(posterior p t y)
    Integrable J (heatLaw p t) ∧
      (∫ y, J y ∂heatLaw p t) = ∫ x, inputScoreDiff U V e x^2 ∂p := by
  let p := gibbs U
  let : IsProbabilityMeasure p := gibbs_probability hIU
  have hDu : MemLp (fderiv ℝ U) 2 p := (lipschitzLp_checked%) hAU hX
  have hDv : MemLp (fderiv ℝ V) 2 p := (lipschitzLp_checked%) hBV hX
  have hf : MemLp (inputScoreDiff U V e) 2 p := (hDv.sub hDu).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ e)
  have hmeas : Measurable (fun z : E×E => inputScoreDiff U V e z.2^2) := by
    have hV : Continuous (fun z : E×E => fderiv ℝ V z.2 e) :=
      (hBV.continuous.comp continuous_snd).clm_apply continuous_const
    have hU : Continuous (fun z : E×E => fderiv ℝ U z.2 e) :=
      (hAU.continuous.comp continuous_snd).clm_apply continuous_const
    exact ((hV.sub hU).pow 2).measurable
  have hProd : Integrable (fun z : E×E => inputScoreDiff U V e z.1^2) (p.prod (stdGaussian E)) :=
    hf.integrable_sq.comp_fst _
  have hJ := gaussian_posterior_integral_joint_integrable p ht hmeas (fun _ => sq_nonneg _) hProd
  have hT := gaussian_posterior_integral_joint p ht hmeas hProd
  simp_rw [posterior_sqrt_eq p ht] at hJ hT
  refine ⟨hJ,hT.trans ?_⟩
  rw [integral_fun_fst (f:=fun x => inputScoreDiff U V e x^2)]
  simp only [probReal_univ,one_smul]
  rfl


theorem gibbs_relativeFisher_initial_upper {U V : E → ℝ} {A B : ℝ≥0}
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hmono : ∀ x y, 0 ≤ (fderiv ℝ V x-fderiv ℝ V y) (x-y))
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hX : MemLp (id : E → E) 2 (gibbs U)) (m : ℝ) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0,
      (1+m*t)^2*relativeFisher (gibbs U) (gibbs V) t ≤
        (∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂(gibbs U))+ε := by
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let G := stdGaussian E
  let S := ∫ z, ‖z‖^2 ∂G
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  let I₀ := ∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂p
  obtain ⟨M,hM,hMdata⟩ := heat_score2_uniform p hX hBV
  let K := 2*(B:ℝ)^2*(S+2*(d:ℝ)+M)
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hbound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      relativeFisher p q t ≤ (1+Real.sqrt t)*I₀+(d:ℝ)*K*(t+Real.sqrt t) := by
    have ht' : 0 < t := ht.1
    let : IsProbabilityMeasure (heatLaw p t) := isProbabilityMeasure_heatLaw p t
    let : IsMarkovKernel (GaussianPosterior.posteriorKernel q (Real.sqrt t)) :=
      GaussianPosterior.posteriorKernel_markov q (Real.sqrt_pos.mpr ht')
    let δ := Real.sqrt t
    have hδ : 0 < δ := Real.sqrt_pos.mpr ht'
    have hδ₂ : δ^2 = t := Real.sq_sqrt ht'.le
    let P := fun y => posterior p t y
    let Q := fun y => posterior q t y
    let Xp := fun y => ∫ x, ‖x-y‖^2 ∂P y
    let Xq := fun y => ∫ x, ‖x-y‖^2 ∂Q y
    have hXp := gaussian_posterior_displacement_integrable p ht'
    have hXpEq := gaussian_posterior_displacement_integral p ht'
    simp_rw [posterior_sqrt_eq p ht'] at hXp hXpEq
    have hQb (y : E) : Xq y ≤ 2*t*(d:ℝ)+t^2*‖fderiv ℝ V y‖^2 :=
      posterior_radial_second_le hV hBV hmono hIV ht' y
    have hmXq : AEStronglyMeasurable Xq (heatLaw p t) := by
      have hh : Measurable (fun z : E×E => ‖z.2-z.1‖^2) := by fun_prop
      have h := hh.stronglyMeasurable.integral_kernel_prod_right'
        (κ:=GaussianPosterior.posteriorKernel q (Real.sqrt t))
      simp_rw [GaussianPosterior.posteriorKernel_apply,posterior_sqrt_eq q ht'] at h
      exact h.aestronglyMeasurable
    have hqS := (hMdata t ht).1
    have hQdom : Integrable (fun y => 2*t*(d:ℝ)+t^2*‖fderiv ℝ V y‖^2) (heatLaw p t) :=
      (integrable_const _).add (hqS.const_mul _)
    have hQpos (y : E) : 0 ≤ Xq y := integral_nonneg fun _ => sq_nonneg _
    have hXq := hQdom.mono' hmXq (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hQpos y)]; exact hQb y)
    have hXqLe : (∫ y, Xq y ∂heatLaw p t) ≤ t*(2*(d:ℝ)+M) := by
      have h := integral_mono hXq hQdom hQb
      have hqi : Integrable (fun y => t^2*‖fderiv ℝ V y‖^2) (heatLaw p t) := hqS.const_mul _
      rw [integral_add (integrable_const _) hqi,integral_const,probReal_univ,one_smul,integral_const_mul] at h
      have hMq := (hMdata t ht).2
      have hSq : t^2 ≤ t := by nlinarith only [mul_nonneg ht'.le (sub_nonneg.mpr ht.2)]
      have h₁ := mul_le_mul_of_nonneg_left hMq (sq_nonneg t)
      have h₂ := mul_le_mul_of_nonneg_right hSq hM
      nlinarith only [h,h₁,h₂]
    have hL (i : Fin d) :
        Integrable (fun y => scoreDifference p q t y (b i)^2) (heatLaw p t) ∧
        (∫ y, scoreDifference p q t y (b i)^2 ∂heatLaw p t) ≤
          (1+δ)*(∫ x, inputScoreDiff U V (b i) x^2 ∂p)+K*(t+δ) := by
      let J := fun y => ∫ x, inputScoreDiff U V (b i) x^2 ∂P y
      obtain ⟨hJ,hJE⟩ := initialProjection_tower hAU hBV hIU hX ht' (b i)
      let C := 2*(1+δ⁻¹)*(B:ℝ)^2
      have hC : 0 ≤ C := by unfold C; positivity
      have hiB : Integrable (fun y => (1+δ)*J y+C*(Xp y+Xq y)) (heatLaw p t) :=
        (hJ.const_mul _).add ((hXp.add hXq).const_mul _)
      have hle (y : E) : scoreDifference p q t y (b i)^2 ≤ (1+δ)*J y+C*(Xp y+Xq y) := by
        have h := relativeScore_square_le_initial_projection hU hV hAU hBV hIU hIV ht' hδ y (b i)
        simpa only [b.orthonormal.norm_eq_one,one_pow,mul_one,C] using h
      have hS (w : Measure E) [IsProbabilityMeasure w] :
          Continuous (directional (fun z => Real.log (density w t z)) (b i)) := by
        have hg := (gaussian_density_contDiff_pos w ht').1
        exact (FisherSpatialCalculus.directional_contDiff (n:=0)
          ((hg.log (fun z => ((gaussian_density_contDiff_pos w ht').2 z).ne')).of_le (by norm_num)) (b i)).continuous
      have hSc : Integrable (fun y => scoreDifference p q t y (b i)^2) (heatLaw p t) :=
        hiB.mono' (((hS p).sub (hS q)).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle y)
      refine ⟨hSc,?_⟩
      have h := integral_mono hSc hiB hle
      have hJi : Integrable (fun y => (1+δ)*J y) (heatLaw p t) := hJ.const_mul _
      have hXi : Integrable (fun y => C*(Xp y+Xq y)) (heatLaw p t) := (hXp.add hXq).const_mul _
      have hXpi : Integrable Xp (heatLaw p t) := hXp
      have hJEqu : (∫ y, J y ∂heatLaw p t) = ∫ x, inputScoreDiff U V (b i) x^2 ∂p := hJE
      rw [integral_add hJi hXi,integral_const_mul,integral_const_mul,
        integral_add hXpi hXq,hJEqu] at h
      change (∫ y, scoreDifference p q t y (b i)^2 ∂heatLaw p t) ≤ _ at h ⊢
      have hPE : (∫ y, Xp y ∂heatLaw p t) = t*S := hXpEq
      rw [hPE] at h
      have hQ : C*(t*S+(∫ y, Xq y ∂heatLaw p t)) ≤ C*(t*S+t*(2*(d:ℝ)+M)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hXqLe) hC
      refine h.trans ((add_le_add (le_refl _) hQ).trans_eq ?_)
      unfold C K
      have hδE : t*δ⁻¹ = δ := by rw [← hδ₂]; field_simp [hδ.ne']
      calc
        _ = (1+δ)*(∫ x, inputScoreDiff U V (b i) x^2 ∂p) +
            2*(B:ℝ)^2*(S+2*(d:ℝ)+M)*(t+t*δ⁻¹) := by ring
        _ = _ := by rw [hδE]
    have hSc (i : Fin d) : Integrable (fun y => scoreDifference p q t y (b i)^2) (heatLaw p t) :=
      (hL i).1
    have hIp (i : Fin d) : Integrable (fun x => inputScoreDiff U V (b i) x^2) p := by
      have hDu : MemLp (fderiv ℝ U) 2 p := (lipschitzLp_checked%) hAU hX
      have hDv : MemLp (fderiv ℝ V) 2 p := (lipschitzLp_checked%) hBV hX
      exact ((hDv.sub hDu).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (b i))).integrable_sq
    have hEq₁ : (∑ i, ∫ y, scoreDifference p q t y (b i)^2 ∂heatLaw p t) =
        relativeFisher p q t := by
      rw [← integral_finsetSum _ (fun i _ => hSc i)]
      unfold relativeFisher
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have he (i : Fin d) : scoreDifference p q t y (b i) =
          directional (logRatio (density p t) (density q t)) (b i) y := by
        have hP := gaussian_density_contDiff_pos p ht'
        have hQ := gaussian_density_contDiff_pos q ht'
        unfold scoreDifference logRatio
        rw [FisherSpatialCalculus.directional_sub
          ((hP.1.log fun x => (hP.2 x).ne').differentiable (by norm_num))
          ((hQ.1.log fun x => (hQ.2 x).ne').differentiable (by norm_num))]
      simp_rw [he]
      exact (fisher_basis_norm%) b _ y
    have hEq₂ : (∑ i, ∫ x, inputScoreDiff U V (b i) x^2 ∂p) = I₀ := by
      rw [← integral_finsetSum _ (fun i _ => hIp i)]
      unfold I₀
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have he (i : Fin d) : inputScoreDiff U V (b i) y =
          directional (fun x => V x-U x) (b i) y := by
        rw [FisherSpatialCalculus.directional_sub hV hU]
        rfl
      simp_rw [he]
      exact (fisher_basis_norm%) b _ y
    have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin d) _ => (hL i).2)
    rw [hEq₁,Finset.sum_add_distrib,← Finset.mul_sum,hEq₂,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
    exact hSum.trans_eq (by unfold δ; ring)
  intro ε hε
  let F := fun t => (1+m*t)^2*((1+Real.sqrt t)*I₀+(d:ℝ)*K*(t+Real.sqrt t))
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : F 0 = I₀ := by simp [F]
  have hmem : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, F t < I₀+ε := by
    have hh : Iio (I₀+ε) ∈ 𝓝 (F 0) := Iio_mem_nhds (by rw [hF0]; linarith)
    exact hF.continuousAt.continuousWithinAt hh
  have hlt : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hmem, hlt, self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t h h1 ht
  exact (mul_le_mul_of_nonneg_left (hbound t ⟨ht,h1.le⟩) (sq_nonneg _)).trans h.le


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem monotone_fderiv_of_strongConvexOn {V : E → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hV : Differentiable ℝ V) (hsc : StrongConvexOn Set.univ m V) (x y : E) :
    0 ≤ (fderiv ℝ V x-fderiv ℝ V y) (x-y) := by
  let g := fun s : ℝ => V (y+s • (x-y))
  have hc : ConvexOn ℝ Set.univ V := hsc.convexOn (fun v => by positivity)
  have hg : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ,?_⟩
    intro s hs t ht a b ha hb hab
    unfold g
    have h := hc.2 (Set.mem_univ (y+s • (x-y))) (Set.mem_univ (y+t • (x-y))) ha hb hab
    rw [show a • (y+s • (x-y))+b • (y+t • (x-y)) =
      y+(a • s+b • t) • (x-y) by
        simp only [smul_add,smul_smul,smul_eq_mul,add_smul]
        rw [show a • y + (a*s) • (x-y) + (b • y + (b*t) • (x-y)) =
            (a+b) • y+(a*s) • (x-y)+(b*t) • (x-y) by
          rw [add_smul]; abel, hab, one_smul]
        abel] at h
    exact h
  have hgd (s : ℝ) : HasDerivAt g (fderiv ℝ V (y+s • (x-y)) (x-y)) s :=
    (hV _).hasFDerivAt.comp_hasDerivAt s (by
      simpa using ((hasDerivAt_id s).smul_const (x-y)).const_add y)
  have h := hg.monotoneOn_deriv (fun s _ => (hgd s).differentiableAt)
    (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_le_one
  rw [(hgd 0).deriv,(hgd 1).deriv,zero_smul,add_zero,one_smul,show y+(x-y)=x by abel] at h
  rw [sub_apply,sub_nonneg]
  exact h

theorem gaussian_gibbs_logSobolev_C11 [Nontrivial E] {U V : E → ℝ} {A B : ℝ≥0} {m : ℝ}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hp : MemLp (id : E → E) 4 (gibbs U)) (hq : MemLp (id : E → E) 2 (gibbs V))
    (hfin : klDiv (gibbs U) (gibbs V) ≠ ⊤) :
    (klDiv (gibbs U) (gibbs V)).toReal ≤
      (∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂(gibbs U))/(2*m) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  exact FisherHeatConsequences.gaussian_gibbs_LSI_of_rightFisher_upper
    (stdOrthonormalBasis ℝ E) (gibbs U) hm hmB hp hq hfin hsc hV hBV.norm_sub_le hIV
    (gibbs_relativeFisher_initial_upper hU hV hAU hBV (monotone_fderiv_of_strongConvexOn hm.le hV hsc)
      hIU hIV (hp.mono_exponent (by norm_num)) m)

end
end ColdStartV13.FisherZeroGibbs
