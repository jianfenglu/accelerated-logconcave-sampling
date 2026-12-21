import ColdStartV13.AppellCoefficients
import ColdStartV13.MoreauFallback

/-!
# Sharp unit Poincaré on the posterior score graph

The smooth pushforward argument scales the input Poincaré constant
by the *Euclidean* Lipschitz constant of the graph map squared.
The intended graph is the actual map in Appendix A, not the direct
product with its supremum norm.
-/

namespace ColdStartV13.JointPoincare

open MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.AppellEnergy ColdStartV13.AppellCoefficients
open scoped ENNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem gradient_continuous {f : V ι → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ (V ι)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem gradient_memLp_of_partial {q : Measure (V ι)} {f : V ι → ℝ}
    (hF : ContDiff ℝ 1 f) (hD : ∀ i, MemLp (partialD i f) 2 q) :
    MemLp (gradient f) 2 q := by
  apply (memLp_two_iff_integrable_sq_norm (gradient_continuous hF).aestronglyMeasurable).mpr
  simp_rw [gradient_sq_norm_eq_partial_energy]
  exact integrable_finsetSum _ (fun i _ => (hD i).integrable_sq)

private theorem partial_memLp_of_gradient {q : Measure (V ι)} {f : V ι → ℝ}
    (hD : MemLp (gradient f) 2 q) (i : ι) :
    MemLp (partialD i f) 2 q := by
  have h := (innerSL ℝ (basisDir i)).comp_memLp' hD
  have he : (innerSL ℝ (basisDir i)) ∘ gradient f = partialD i f := by
    funext x
    change inner ℝ (basisDir i) (gradient f x) = fderiv ℝ f x (basisDir i)
    rw [real_inner_comm (gradient f x) (basisDir i),inner_gradient_left]
  rwa [he] at h

private theorem gradient_PI_of_coordinate {q : Measure (V ι)} {c : ℝ}
    (hP : CoordinatePoincare q c) {f : V ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hF : MemLp f 2 q) (hD : MemLp (gradient f) 2 q) :
    variance f q ≤ c * ∫ x, ‖gradient f x‖^2 ∂q := by
  have h := partial_memLp_of_gradient hD
  simp_rw [gradient_sq_norm_eq_partial_energy]
  rw [integral_finsetSum Finset.univ (fun i _ => (h i).integrable_sq)]
  exact hP f hf hF h

private theorem coordinate_PI_of_gradient {q : Measure (V ι)} {c : ℝ}
    (hP : ∀ f : V ι → ℝ, ContDiff ℝ 1 f → MemLp f 2 q →
      MemLp (gradient f) 2 q → variance f q ≤ c*∫ x, ‖gradient f x‖^2 ∂q) :
    CoordinatePoincare q c := by
  intro f hf hF hd
  have h := hP f hf hF (gradient_memLp_of_partial hf hd)
  simp_rw [gradient_sq_norm_eq_partial_energy] at h
  rwa [integral_finsetSum Finset.univ (fun i _ => (hd i).integrable_sq)] at h

omit [DecidableEq ι] [DecidableEq κ] in
private theorem gradient_norm_comp_le {Φ : V ι → V κ} {f : V κ → ℝ}
    (hf : Differentiable ℝ f) (hΦ : Differentiable ℝ Φ) {L : NNReal} (hL : LipschitzWith L Φ)
    (z : V ι) :
    ‖gradient (f ∘ Φ) z‖ ≤ (L:ℝ)*‖gradient f (Φ z)‖ := by
  simp only [gradient, LinearIsometryEquiv.norm_map]
  rw [fderiv_comp z (hf (Φ z)) (hΦ z)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_comm (L:ℝ) _ ▸
    mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _)

/-- Exact Poincaré scaling under a genuinely C¹ Lipschitz map between
finite Euclidean spaces. The constant is the squared Lipschitz
constant, not an enlarged coordinatewise bound. -/
theorem coordinatePoincare_map_smooth {q : Measure (V ι)} {c : ℝ} (hc : 0 ≤ c)
    (hP : CoordinatePoincare q c) {Φ : V ι → V κ} (hΦ : ContDiff ℝ 1 Φ)
    {L : NNReal} (hL : LipschitzWith L Φ) :
    CoordinatePoincare (q.map Φ) (c*(L:ℝ)^2) := by
  apply coordinate_PI_of_gradient
  intro f hfc hf hd
  let g := f ∘ Φ
  have hgc : ContDiff ℝ 1 g := hfc.comp hΦ
  have hqΦ : AEMeasurable Φ q := hΦ.continuous.measurable.aemeasurable
  have hg : MemLp g 2 q := hf.comp_of_map hqΦ
  let B (x : V ι) := (L:ℝ)*‖gradient f (Φ x)‖
  have hB : MemLp B 2 q := ((hd.comp_of_map hqΦ).norm).const_smul (L:ℝ)
  have hBN (x) : ‖gradient g x‖ ≤ B x :=
    gradient_norm_comp_le hfc.differentiable_one hΦ.differentiable_one hL x
  have hgD : MemLp (gradient g) 2 q :=
    hB.mono' (gradient_continuous hgc).aestronglyMeasurable (.of_forall hBN)
  have hv := gradient_PI_of_coordinate hP hgc hg hgD
  have hfe : (∫ x, ‖gradient f x‖^2 ∂q.map Φ) =
      ∫ x, ‖gradient f (Φ x)‖^2 ∂q :=
    integral_map hqΦ (((gradient_continuous hfc).norm.pow 2).aestronglyMeasurable)
  have henergy : (∫ x, ‖gradient g x‖^2 ∂q) ≤ (L:ℝ)^2*(∫ x, ‖gradient f (Φ x)‖^2 ∂q) := by
    rw [← integral_const_mul]
    refine integral_mono (hgD.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)) ?_ ?_
    · simpa only [B,mul_pow] using hB.integrable_sq
    · intro x
      have h := pow_le_pow_left₀ (norm_nonneg _) (hBN x) 2
      simpa only [B,mul_pow] using h
  rw [hfe, variance_map hfc.continuous.measurable.aemeasurable hqΦ]
  exact hv.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left henergy hc)

omit [DecidableEq ι] [DecidableEq κ] in
private def mollifyMap (b : ContDiffBump (0 : V ι)) (Φ : V ι → V κ) (x : V ι) : V κ :=
  ∫ z, b.normed (volume : Measure (V ι)) z • Φ (x-z)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mollifyMap_integrable (b : ContDiffBump (0 : V ι))
    {Ψ : V ι → V κ} (hΨ : Continuous Ψ) :
    Integrable (fun z => b.normed (volume : Measure (V ι)) z • Ψ z) volume :=
  (b.continuous_normed.smul hΨ).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.smul_right

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mollifyMap_contDiff (b : ContDiffBump (0 : V ι))
    {Φ : V ι → V κ} (hΦ : Continuous Φ) :
    ContDiff ℝ 1 (mollifyMap b Φ) :=
  b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ (E := V κ))
    (n := 1) b.contDiff_normed hΦ.locallyIntegrable

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mollifyMap_difference_le (b : ContDiffBump (0 : V ι))
    {Ψ₁ Ψ₂ : V ι → V κ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂) (a : ℝ)
    (h : ∀ z ∈ Metric.ball (0 : V ι) b.rOut, ‖Ψ₁ z-Ψ₂ z‖ ≤ a) :
    ‖(∫ z, b.normed (volume : Measure (V ι)) z • Ψ₁ z) -
      ∫ z, b.normed (volume : Measure (V ι)) z • Ψ₂ z‖ ≤ a := by
  rw [← integral_sub (mollifyMap_integrable b h₁) (mollifyMap_integrable b h₂)]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∫ z, a*b.normed (volume : Measure (V ι)) z := by
      refine norm_integral_le_of_norm_le (b.integrable_normed.const_mul a) (ae_of_all _ fun z => ?_)
      rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed z), mul_comm a]
      by_cases hz : z ∈ Metric.ball (0 : V ι) b.rOut
      · exact mul_le_mul_of_nonneg_left (h z hz) (b.nonneg_normed z)
      · have h0 : b.normed (volume : Measure (V ι)) z = 0 := by
          have hn : z ∉ Function.support (b.normed (volume : Measure (V ι))) := by
            rwa [b.support_normed_eq]
          exact Function.notMem_support.mp hn
        simp [h0]
    _ = a := by rw [integral_const_mul,b.integral_normed,mul_one]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mollifyMap_lipschitz (b : ContDiffBump (0 : V ι))
    {Φ : V ι → V κ} {L : NNReal} (hL : LipschitzWith L Φ) :
    LipschitzWith L (mollifyMap b Φ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  unfold mollifyMap
  refine mollifyMap_difference_le b
    (hL.continuous.comp (continuous_const.sub continuous_id))
    (hL.continuous.comp (continuous_const.sub continuous_id)) _ ?_
  intro z _
  have h := hL.norm_sub_le (x-z) (y-z)
  rwa [show x-z-(y-z)=x-y by abel] at h

omit [DecidableEq ι] [DecidableEq κ] in
private theorem mollifyMap_error_le (b : ContDiffBump (0 : V ι))
    {Φ : V ι → V κ} {L : NNReal} (hL : LipschitzWith L Φ) (x : V ι) :
    ‖mollifyMap b Φ x-Φ x‖ ≤ (L:ℝ)*b.rOut := by
  unfold mollifyMap
  rw [← b.integral_normed_smul volume (Φ x)]
  refine mollifyMap_difference_le b
    (hL.continuous.comp (continuous_const.sub continuous_id)) continuous_const _ ?_
  intro z hz
  have h := hL.norm_sub_le (x-z) x
  rw [show x-z-x = -z by abel,norm_neg] at h
  have hz' : ‖z‖ < b.rOut := by simpa only [Metric.mem_ball,dist_zero_right] using hz
  exact h.trans (mul_le_mul_of_nonneg_left hz'.le L.coe_nonneg)

omit [DecidableEq ι] in
private theorem gradient_compact {f : V ι → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (gradient f) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_
  intro x hx
  by_contra hn
  exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hn])

/-- Exact normalized Poincaré inherited by a Lipschitz pushforward,
without assuming the graph is smooth. Convolving the graph with a
mass-one positive compact bump retains exactly its Lipschitz
constant. Compact C¹ output tests allow dominated convergence. -/
theorem coordinatePoincare_map_lipschitz_unit {q : Measure (V ι)} [IsProbabilityMeasure q]
    {c : ℝ} (hc : 0 ≤ c) (hP : CoordinatePoincare q c)
    {Φ : V ι → V κ} {L : NNReal} (hL : LipschitzWith L Φ) (hunit : c*(L:ℝ)^2 ≤ 1) :
    CoordinatePoincare (q.map Φ) 1 := by
  let qm := q.map Φ
  have hm : Measurable Φ := hL.continuous.measurable
  let : IsProbabilityMeasure qm := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply coordinate_PI_of_gradient
  intro f hf hfI hdI
  simp only [one_mul]
  have hcompact (g : V κ → ℝ) (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) :
      (1:ℝ) * variance g qm ≤ ∫ x, ‖gradient g x‖^2 ∂qm := by
    let ε := fun n : ℕ => 1/((n:ℝ)+1)
    have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    let b (n : ℕ) : ContDiffBump (0 : V ι) :=
      ⟨ε n/2,ε n,half_pos (hε n),half_lt_self (hε n)⟩
    let Ψ (n : ℕ) := mollifyMap (b n) Φ
    have hΨ (n : ℕ) : ContDiff ℝ 1 (Ψ n) := mollifyMap_contDiff (b n) hL.continuous
    have hΨL (n : ℕ) : LipschitzWith L (Ψ n) := mollifyMap_lipschitz (b n) hL
    have hΨt (x : V ι) : Tendsto (fun n => Ψ n x) atTop (𝓝 (Φ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      apply squeeze_zero (fun n => norm_nonneg _) (fun n => mollifyMap_error_le (b n) hL x)
      simpa only [mul_zero] using hbt.const_mul (L:ℝ)
    let m (n : ℕ) := q.map (Ψ n)
    let G (x : V κ) : ℝ := ‖gradient g x‖^2
    let bG (x : V κ) : ℝ := (g x)^2
    have hGc : Continuous G := (gradient_continuous hg).norm.pow 2
    obtain ⟨C,hC⟩ := hg.continuous.bounded_above_of_compact_support hgK
    obtain ⟨D,hD⟩ := (gradient_continuous hg).bounded_above_of_compact_support (gradient_compact hgK)
    have ht (h : V κ → ℝ) (hh : Continuous h) (M : ℝ) (hM : ∀ x, ‖h x‖ ≤ M) :
        Tendsto (fun n => ∫ x, h x ∂m n) atTop (𝓝 (∫ x, h x ∂qm)) := by
      have hm' : (∫ x, h x ∂qm) = ∫ x, h (Φ x) ∂q :=
        integral_map hm.aemeasurable hh.aestronglyMeasurable
      have hmN (n : ℕ) : (∫ x, h x ∂m n) = ∫ x, h (Ψ n x) ∂q :=
        integral_map (hΨ n).continuous.measurable.aemeasurable hh.aestronglyMeasurable
      simp_rw [hm',hmN]
      exact tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun n => (hh.comp (hΨ n).continuous).aestronglyMeasurable) (integrable_const M)
        (fun n => ae_of_all _ fun x => hM _) (ae_of_all _ fun x => (hh.tendsto _).comp (hΨt x))
    have htsq := ht bG (hg.continuous.pow 2) (C^2) (by
      intro x
      change ‖(g x)^2‖ ≤ C^2
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC _) _)
    have htg := ht g hg.continuous C hC
    have htG := ht G hGc (D^2) (by
      intro x
      change ‖‖gradient g x‖^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD _) _)
    have hvar : Tendsto (fun n => variance g (m n)) atTop (𝓝 (variance g qm)) := by
      have hvN (n : ℕ) : variance g (m n) = (∫ x, bG x ∂m n)-(∫ x, g x ∂m n)^2 := by
        let : IsProbabilityMeasure (m n) :=
          (Measure.isProbabilityMeasure_map_iff (hΨ n).continuous.measurable.aemeasurable).mpr inferInstance
        exact variance_eq_sub (hg.continuous.memLp_of_hasCompactSupport hgK)
      rw [variance_eq_sub (hg.continuous.memLp_of_hasCompactSupport hgK)]
      simp_rw [hvN]
      exact htsq.sub (htg.pow 2)
    rw [one_mul]
    refine le_of_tendsto_of_tendsto' hvar htG fun n => ?_
    let : IsProbabilityMeasure (m n) :=
      (Measure.isProbabilityMeasure_map_iff (hΨ n).continuous.measurable.aemeasurable).mpr inferInstance
    refine (gradient_PI_of_coordinate (coordinatePoincare_map_smooth hc hP (hΨ n) (hΨL n)) hg
      (hg.continuous.memLp_of_hasCompactSupport hgK)
      ((gradient_continuous hg).memLp_of_hasCompactSupport (gradient_compact hgK))).trans ?_
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hunit
  simpa only [one_mul] using GibbsPoincareLowerOnly.poincare_of_compact_tests qm 1 hcompact hf hfI hdI

open ColdStartV13.GaussianConvolution

private theorem norm_joint_sub_sq (F : V ι → ℝ) (a r : ℝ) (x y : V ι) :
    ‖jointMap F a r x-jointMap F a r y‖^2 =
      ‖x-y‖^2/(Real.sqrt 2*r)^2+‖gradient F x-gradient F y‖^2/(a*(Real.sqrt 2*r))^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [PiLp.sub_apply,jointMap_position,jointMap_score,div_sub_div_same,div_pow,
    ← sum_div,EuclideanSpace.real_norm_sq_eq]

/-- The normalized position/force graph has the *Euclidean*
Lipschitz constant 1/r under the actual a-Lipschitz prior force. -/
theorem jointMap_lipschitz (F : V ι → ℝ) {a : NNReal} {r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hL : LipschitzWith a (fderiv ℝ F)) :
    LipschitzWith ⟨r⁻¹,inv_nonneg.mpr hr.le⟩ (jointMap F a r) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [dist_eq_norm,dist_eq_norm]
  have h : ‖gradient F x-gradient F y‖ ≤ (a:ℝ)*‖x-y‖ := by
    simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map] using hL.norm_sub_le x y
  have hax : 0 < (a:ℝ) := ha
  have h₂ : (Real.sqrt 2*r)^2 = 2*r^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  change ‖jointMap F a r x-jointMap F a r y‖ ≤ r⁻¹*‖x-y‖
  apply (abs_le_of_sq_le_sq' ?_ (by positivity : 0 ≤ r⁻¹ * ‖x-y‖)).2
  rw [norm_joint_sub_sq,h₂]
  calc
    _ ≤ ‖x-y‖^2/(2*r^2)+((a:ℝ)*‖x-y‖)^2/((a:ℝ)*(Real.sqrt 2*r))^2 := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _))
    _ = (r⁻¹*‖x-y‖)^2 := by
      simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [hr.ne', hax.ne']
      ring

omit [DecidableEq ι] in
private theorem norm_mix_sub_sq (x y u : V ι) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    ‖s • x+t • y-u‖^2 = s*‖x-u‖^2+t*‖y-u‖^2-s*t*‖x-y‖^2 := by
  have he : s • x+t • y-u = s • (x-u)+t • (y-u) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hst,one_smul]
  have hl : x-u-(y-u) = x-y := by abel
  have hh : ‖x-y‖^2 = ‖x-u‖^2+‖y-u‖^2-2*inner ℝ (x-u) (y-u) := by
    rw [← hl,norm_sub_sq_real]; ring
  rw [he,norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht,
    real_inner_smul_left,real_inner_smul_right,hh]
  rw [show t=1-s by linarith]
  ring

omit [DecidableEq ι] in
private theorem posteriorPotential_strongConvex {F : V ι → ℝ}
    (hF : ConvexOn ℝ univ F) (m : ℝ) (y : V ι) :
    StrongConvexOn univ m (fun x => F x+(m/2)*‖x-y‖^2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz s t hs ht hst
  have h := hF.2 hx hz hs ht hst
  change F (s • x+t • z)+(m/2)*‖s • x+t • z-y‖^2 ≤
    s*(F x+(m/2)*‖x-y‖^2)+t*(F z+(m/2)*‖z-y‖^2)-s*t*(m/2*‖x-z‖^2)
  rw [norm_mix_sub_sq x z y s t hs ht hst]
  have h' : F (s • x+t • z) ≤ s*F x+t*F z := h
  exact (add_le_add h' le_rfl).trans_eq (by ring)

/-- Unit Poincaré for the actual posterior score graph in Appendix A.
The base Gaussian tilt supplies curvature 1/r², and the graph
supplies Lipschitz constant 1/r. Only C¹,¹ is needed for the prior,
not graph differentiability. -/
theorem jointLaw_poincare_unit (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) :
    CoordinatePoincare (jointLaw (GibbsCurvature.gibbs F) r y F a) 1 := by
  let m : ℝ := (r^2)⁻¹
  let W : V ι → ℝ := fun z => F z+(m/2)*‖z-y‖^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hWc : Continuous W := hF.continuous.add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hWcv : StrongConvexOn univ m W := posteriorPotential_strongConvex hcv m y
  let FV : V ι → ℝ := fun z => r^2*F z
  have hFV : ConvexOn ℝ univ FV := by
    exact hcv.smul (sq_nonneg r)
  have hcFV : Continuous FV := continuous_const.mul hF.continuous
  let x₀ := ConvexAnalysis.prox (fun z => (FV z : EReal)) y
  have hmode (z : V ι) : W x₀ ≤ W z := by
    have h := MoreauFallback.unit_prox_minimizes FV hFV hcFV y z
    change FV x₀ + ‖x₀-y‖^2/2 ≤ FV z + ‖z-y‖^2/2 at h
    have hW (v : V ι) : r^2 * W v = FV v+‖v-y‖^2/2 := by
      dsimp [W,FV,m]
      field_simp [hr.ne']
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    rwa [hW,hW]
  let : IsProbabilityMeasure (GibbsCurvature.gibbs W) :=
    GibbsCurvature.gibbs_probability (GibbsCurvature.gibbs_integrable_of_mode hm hWcv hWc x₀ hmode)
  have hP := gibbs_coordinate_poincare hm hWc hWcv x₀ hmode
  have hpost : posterior (GibbsCurvature.gibbs F) r y = GibbsCurvature.gibbs W :=
    GaussianGibbsIBP.posterior_eq_gibbs_precision F hZ r y
  unfold jointLaw
  rw [hpost]
  apply coordinatePoincare_map_lipschitz_unit (inv_nonneg.mpr hm.le) hP (jointMap_lipschitz F ha hr hL)
  change m⁻¹*(r⁻¹)^2 ≤ 1
  dsimp [m]
  rw [inv_inv,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hr.ne')]

/-- Appendix A's actual normalized Appell coefficient tensor has the
unit L² contraction bound on the true jointly standardized posterior.
There are no smooth-graph, polynomial moments, Appell-derivative, or
Poincaré premises left. -/
theorem jointLaw_appell_HS_energy (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (n : ℕ) (T : (Fin n → Sum ι ι) → ℝ) :
    let q := jointLaw (GibbsCurvature.gibbs F) r y F a
    (∫ z, (contract q n T z)^2 ∂q) ≤ ∑ ix, (T ix)^2 := by
  intro q
  let : IsProbabilityMeasure (GibbsCurvature.gibbs F) := GibbsCurvature.gibbs_probability hZ
  simpa only [one_pow,one_mul] using
    jointLaw_contract_energy_le (GibbsCurvature.gibbs F) hr y F a hF hL
      (c := 1) zero_le_one (jointLaw_poincare_unit F ha hF hcv hL hZ hr y) n T

omit [DecidableEq ι] in
private theorem contract_memLp (q : Measure (V ι)) (hq : PolynomialMoments q)
    (n : ℕ) (T : (Fin n → ι) → ℝ) : MemLp (contract q n T) 2 q := by
  let p := contractPoly q n T
  apply (memLp_two_iff_integrable_sq (hq p).aestronglyMeasurable).mpr
  change Integrable (fun z => (contract q n T z)^2) q
  have he : (fun z => (contract q n T z)^2) = eval (p^2) := by
    funext z
    simp [contract,p,eval]
  rw [he]
  exact hq _

omit [DecidableEq ι] in
private theorem cauchy_integral (q : Measure (V ι)) {f g : V ι → ℝ}
    (hf : MemLp f 2 q) (hg : MemLp g 2 q) :
    |∫ z, f z*g z ∂q| ≤
      Real.sqrt (∫ z, (f z)^2 ∂q) * Real.sqrt (∫ z, (g z)^2 ∂q) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have ht : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) q := by simpa only [ht] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) q := by simpa only [ht] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans ?_ h
  simpa only [Real.norm_eq_abs, abs_mul] using
    (norm_integral_le_integral_norm (μ := q) (f := fun z => f z*g z))

/-- The mixed Appell moment has operator norm at most one across the
two independently chosen groups of tensor slots on the true
standardized joint posterior. -/
theorem jointLaw_appell_split_energy (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ)
    (T : (Fin m → Sum ι ι) → ℝ) (S : (Fin n → Sum ι ι) → ℝ) :
    let q := jointLaw (GibbsCurvature.gibbs F) r y F a
    |∫ z, contract q m T z*contract q n S z ∂q| ≤
      Real.sqrt (∑ i, (T i)^2) * Real.sqrt (∑ j, (S j)^2) := by
  intro q
  let : IsProbabilityMeasure (GibbsCurvature.gibbs F) := GibbsCurvature.gibbs_probability hZ
  have hq : PolynomialMoments q :=
    jointLaw_polynomialMoments (GibbsCurvature.gibbs F) hr y F a hF hL
  refine (cauchy_integral q (contract_memLp q hq m T) (contract_memLp q hq n S)).trans ?_
  have hT := jointLaw_appell_HS_energy F ha hF hcv hL hZ hr y m T
  have hS := jointLaw_appell_HS_energy F ha hF hcv hL hZ hr y n S
  exact mul_le_mul (Real.sqrt_le_sqrt hT) (Real.sqrt_le_sqrt hS) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end

end ColdStartV13.JointPoincare
