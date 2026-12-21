import ColdStartV13.EulerEntropyRate
import ColdStartV13.EulerEndpointEntropy
import ColdStartV13.EulerRightEndpointDecay

/-!
# V12.06: actual finite-time exact LMC on the unit Moreau envelope

This uses the same bounded-step Gaussian Euler kernel and strong convexity
as the manuscript's large-condition-number fallback. It closes the exact
LMC mixing leg only, not the outer rounding/query-accounting theorem.
-/

namespace ColdStartV13.V13ExactMoreauLMC

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Metric InformationTheory ConvexAnalysis
open ColdStartV13.EulerMixtureDensity ColdStartV13.ApproxLMCTransfer
open ColdStartV13.GibbsCurvature ColdStartV13.ExactLMCMixing
open ColdStartV13.EulerEntropyRate ColdStartV13.EulerEndpointEntropy ColdStartV13.EulerRightEndpointDecay
open scoped RealInnerProductSpace ENNReal NNReal ProbabilityTheory Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [Nontrivial E]

/-- One checked Euler step composes the true entropy differential bound
with a one-sided entropy estimate at zero. -/
theorem exact_entropy_one_step {W : E → ℝ} (hW : ContDiff ℝ 1 W) {m : ℝ} (hm : 0 < m)
    (hSC : StrongConvexOn univ m W) (hW0 : ∀ y, 0 ≤ W y) (hWq : ∀ y, W y ≤ ‖y‖^2/2)
    (hG1 : ∀ y, ‖gradient W y‖ ≤ ‖y‖) (hG : LipschitzWith 1 (gradient W))
    (μ : Measure E) [IsProbabilityMeasure μ] (hK0 : klDiv μ (gibbs W) ≠ ⊤)
    {θ : ℝ} (hθ : 0 < θ) (hM : Integrable (fun x => Real.exp (θ*‖x‖^2)) μ)
    (hX : MemLp (fun x : E => x) 2 μ)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/4) :
    let g := gradient W
    let K := fun u => (klDiv (interpolationLaw g u μ) (gibbs W)).toReal
    klDiv (interpolationLaw g h μ) (gibbs W) ≠ ⊤ ∧
    K h ≤ Real.exp (-m*h)*(klDiv μ (gibbs W)).toReal +
      (1-Real.exp (-m*h))*(6*(Module.finrank ℝ E : ℝ)*h/m) := by
  intro g K
  let M₂ := 4*(∫ x, ‖x‖^2 ∂μ)+2*(Module.finrank ℝ E : ℝ)
  let e := fun t => Real.log (((Real.sqrt (1-2*t))⁻¹)^Module.finrank ℝ E) +
    t/(4*(1-2*t))*M₂
  have hg := hG.continuous.measurable
  have hHD := hW.differentiable (by norm_num)
  have hConv := hSC.mono hm.le
  have hWZ : W 0 = 0 := le_antisymm (by simpa using hWq (0:E)) (hW0 0)
  have hWI := gibbs_integrable_of_mode hm hSC hW.continuous 0 (fun y => hWZ.symm ▸ hW0 y)
  have hXI := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hEb (t : ℝ) (ht : 0 < t) (ht' : t < 1/2) :=
    euler_right_entropy_bound hHD hConv hG hW0 hWq hG1 hWI μ hK0 hθ hM hXI ht ht'
  refine ⟨(hEb h hh (by linarith)).1,?_⟩
  have hde (t : ℝ) (ht : t ∈ Ioc 0 h) :
      ∃ k', HasDerivAt K k' t ∧ k' ≤ -m*K t+6*(Module.finrank ℝ E : ℝ)*h :=
    euler_entropy_rate hW hm hSC hW0 hWq hG1 hG μ hθ hM ht.1 ht.2 hh' hX
  have hC : ContinuousOn K (Ioc 0 h) := fun t ht => by
    obtain ⟨k',hk,_⟩ := hde t ht
    exact hk.continuousAt.continuousWithinAt
  have heC : ContinuousAt e (0:ℝ) := by
    unfold e
    have hb : ContinuousAt (fun t : ℝ => 1-2*t) (0:ℝ) := by fun_prop
    have hs : ContinuousAt (fun t : ℝ => Real.sqrt (1-2*t)) (0:ℝ) :=
      Real.continuous_sqrt.continuousAt.comp hb
    have hs0 : Real.sqrt (1-2*(0:ℝ)) ≠ 0 := by norm_num
    have hL := (hs.inv₀ hs0).pow (Module.finrank ℝ E)
    have hL0 : ((Real.sqrt (1-2*(0:ℝ)))⁻¹)^Module.finrank ℝ E ≠ 0 := by norm_num
    have hC := (continuous_id.continuousAt (x:=(0:ℝ))).div (continuousAt_const.mul hb)
      (by norm_num : (4:ℝ)*(1-2*0) ≠ 0)
    exact (hL.log hL0).add (hC.mul continuousAt_const)
  have he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousWithinAt e (Ioi (0:ℝ)) 0 := heC.continuousWithinAt
    have h0 : e 0 = 0 := by simp [e]
    rwa [ContinuousWithinAt,h0] at h
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), K t ≤ K 0+e t := by
    have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < (1:ℝ)/2 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₀,h₁] with t ht ht'
    simpa only [K,e,M₂,interpolationLaw_zero g hg] using (hEb t ht ht').2
  have hE := decay_of_right_endpoint hm hh hC
    (fun t ht => hde t ⟨ht.1,ht.2.le⟩) he hu
  simpa only [K,interpolationLaw_zero g hg] using hE

/-- Exact chain bound from an isotropic Gaussian for normalized smooth
strongly log-concave W, with no oracle or semigroup assumption. -/
theorem exact_euler_chain_entropy {W : E → ℝ} (hW : ContDiff ℝ 1 W) {m : ℝ} (hm : 0 < m)
    (hSC : StrongConvexOn univ m W) (hW0 : ∀ y, 0 ≤ W y) (hWq : ∀ y, W y ≤ ‖y‖^2/2)
    (hG1 : ∀ y, ‖gradient W y‖ ≤ ‖y‖) (hG : LipschitzWith 1 (gradient W))
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/4)
    (hGcontract : ∀ x, ‖eulerMean (gradient W) h x‖ ≤ ‖x‖)
    (hK : klDiv (stdGaussian E) (gibbs W) ≠ ⊤) (N : ℕ) :
    let g := gradient W
    let K := fun n => (klDiv (lmcLaw g h n) (gibbs W)).toReal
    klDiv (lmcLaw g h N) (gibbs W) ≠ ⊤ ∧
    K N ≤ Real.exp (-m*(N:ℝ)*h)*K 0 +
      (1-Real.exp (-m*(N:ℝ)*h))*(6*(Module.finrank ℝ E : ℝ)*h/m) := by
  intro g K
  have hg := hG.continuous.measurable
  have hStep (n : ℕ) (hfin : klDiv (lmcLaw g h n) (gibbs W) ≠ ⊤) :
      klDiv (lmcLaw g h (n+1)) (gibbs W) ≠ ⊤ ∧
      K (n+1) ≤ Real.exp (-m*h)*K n+(1-Real.exp (-m*h))*(6*(Module.finrank ℝ E : ℝ)*h/m) := by
    let μ := lmcLaw g h n
    have hμ : IsProbabilityMeasure μ := lmcLaw_probability g hg h n
    obtain ⟨θ,hθ,hM⟩ := lmc_exp_moment g hg hh hGcontract n
    have hX : MemLp (fun x : E => x) 2 μ :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (lmcLaw_second_moment g hg hh hGcontract n).1
    exact exact_entropy_one_step hW hm hSC hW0 hWq hG1 hG μ hfin hθ hM hX hh hh'
  have hfin (n : ℕ) : klDiv (lmcLaw g h n) (gibbs W) ≠ ⊤ := by
    induction n with
    | zero => exact hK
    | succ n ih => exact (hStep n ih).1
  exact ⟨hfin N,decay_on_grid (fun n => (hStep n (hfin n)).2) N⟩

/-- Source exact LMC subroutine at the rounded target; the only numerical
premises are precisely the step cap, warm decay, and bias schedule. -/
theorem exact_moreau_lmc_tv {V : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hV : StrongConvexOn univ s V) (hVD : Differentiable ℝ V) (h0 : V 0 = 0) (hn : ∀ x, 0 ≤ V x)
    {h δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1/4) (hδ : 0 ≤ δ) (N : ℕ) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    let g := gradient W
    let π := gibbs W
    let m := 1/(1+1/s)
    let d : ℝ := Module.finrank ℝ E
    Real.exp (-m*(N:ℝ)*h)*(d/2)*Real.log (1+1/s) ≤ δ^2 →
    6*d*h/m ≤ δ^2 →
    TVTransfer.eventTV (lmcLaw g h N) π ≤ δ := by
  intro W g π m d hWarm hBias
  let f := fun z => (V z : EReal)
  let hc := hVD.continuous
  have hm : 0 < m := by unfold m; positivity
  have hVcv := strongConvexOn_zero.mp (hV.mono hs.le)
  have hF : ConvexFun f := convexFun_coe_iff.mpr hVcv
  have hFl : LowerSemicontinuous f := (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hFp : IsProper f := ⟨fun _ => EReal.bot_lt_coe _,⟨0,EReal.coe_lt_top _⟩⟩
  have hWD : Differentiable ℝ W :=
    fun x => (MoreauFallback.unit_moreau_finite V hVcv hc x).differentiableAt
  have hWstr : StrongConvexOn univ m W := MoreauFallback.unit_moreau_fallback_curvature V hV hc hs
  have hWeq (x : E) : W x = V (prox f x)+‖prox f x-x‖^2/2 := by
    simpa [W,f] using hF.toReal_moreauEnvelope hFl hFp (by norm_num : (0:ℝ) < 1) x
  have hG : LipschitzWith 1 g := MoreauFallback.unit_gradient_lipschitz f hF hFl hFp
  have hWn (x : E) : 0 ≤ W x := by rw [hWeq]; exact add_nonneg (hn _) (by positivity)
  have hWq (x : E) : W x ≤ ‖x‖^2/2 := by
    rw [hWeq]
    have h := MoreauFallback.unit_prox_minimizes V hVcv hc x (0:E)
    simpa only [h0,zero_sub,norm_neg,zero_add] using h
  have hW₀ : W 0 = 0 := le_antisymm (by simpa using hWq (0:E)) (hWn 0)
  have hW : ContDiff ℝ 1 W := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨hWD,?_⟩
    rw [show fderiv ℝ W = (toDual ℝ E) ∘ g from funext fun _ => toDual_gradient.symm]
    exact (toDual ℝ E).continuous.comp hG.continuous
  have hg0 : g 0 = 0 := ProxEllipsoid.gradient_at_mode_zero 0 (fun x => hW₀.symm ▸ hWn x)
  have hG1 (x : E) : ‖g x‖ ≤ ‖x‖ := by
    simpa only [dist_eq_norm,hg0,sub_zero,NNReal.coe_one,one_mul] using hG.dist_le_mul x 0
  have hGcontract : ∀ x, ‖eulerMean g h x‖ ≤ ‖x‖ :=
    moreau_euler_contract hVcv hVD (fun x => h0.symm ▸ hn x) hh.le (hh'.trans (by norm_num))
  have hpZ := gibbs_integrable_of_mode hm hWstr hWD.continuous 0 (fun x => hW₀.symm ▸ hWn x)
  have hπ : IsProbabilityMeasure π := gibbs_probability hpZ
  have hρ := lmcLaw_probability g hG.continuous.measurable h N
  have hK0 := moreau_gaussianWarmKL hs hV hc h0 hn
  have hF0 : klDiv (stdGaussian E) π ≠ ⊤ := ne_of_lt (hK0.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hFin,hKL⟩ := exact_euler_chain_entropy hW hm hWstr hWn hWq hG1 hG hh hh' hGcontract hF0 N
  have hwpos : 0 ≤ d/2*Real.log (1+1/s) := by
    apply mul_nonneg (by dsimp only [d]; positivity)
    apply Real.log_nonneg
    have : 0 ≤ 1/s := by positivity
    linarith
  have hKL₀ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK0
  rw [ENNReal.toReal_ofReal hwpos] at hKL₀
  change (klDiv (stdGaussian E) π).toReal ≤ d/2*Real.log (1+1/s) at hKL₀
  have hWarm' : Real.exp (-m*(N:ℝ)*h)*(klDiv (stdGaussian E) π).toReal ≤ δ^2 :=
    (mul_le_mul_of_nonneg_left hKL₀ (Real.exp_pos _).le).trans (by
      convert hWarm using 1
      ring)
  have hBias' : (1-Real.exp (-m*(N:ℝ)*h))*(6*d*h/m) ≤ δ^2 :=
    (mul_le_of_le_one_left (by dsimp only [d]; positivity) (sub_le_self 1 (Real.exp_pos (-m*(N:ℝ)*h)).le)).trans hBias
  change (klDiv (lmcLaw g h N) π).toReal ≤ Real.exp (-m*(N:ℝ)*h)*(klDiv (stdGaussian E) π).toReal +
    (1-Real.exp (-m*(N:ℝ)*h))*(6*d*h/m) at hKL
  have hthe : (klDiv (lmcLaw g h N) π).toReal ≤ 2*δ^2 := by linarith only [hKL,hWarm',hBias']
  have hthe' := ENNReal.ofReal_le_ofReal hthe
  rw [ENNReal.ofReal_toReal hFin] at hthe'
  exact (TVTransfer.eventTV_le_sqrt_of_klDiv_le (by positivity) hthe').trans_eq (by
    rw [show 2*δ^2/2 = δ^2 by ring, Real.sqrt_sq hδ])

end
end ColdStartV13.V13ExactMoreauLMC
