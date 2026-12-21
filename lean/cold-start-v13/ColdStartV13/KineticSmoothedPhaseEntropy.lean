import ColdStartV13.HeatKLCap
import ColdStartV13.SourceMomentumDensity
import ColdStartV13.KineticSourceHeatRule

/-! An independent KL envelope for the phase after both positive Gaussian
noises. The pre-noise joint law may be singular. -/
namespace ColdStartV13.KineticSmoothedPhaseEntropy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open InnerProductSpace ColdStartV13.HeatEquation
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatConditionalDissipation
open ColdStartV13.GibbsCurvature ColdStartV13.ExactLMCMixing ColdStartV13.HeatKLCap
open ColdStartV13.SourcePhaseRetained ColdStartV13.SourceMomentumDensity
open ColdStartV13.ComparisonMomentStep ColdStartV13.KineticSourceHeatRule
open ColdStartV13.TauCetiPort
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem retained_momentum_is_heat (β : Measure (E×E)) [IsProbabilityMeasure β]
    {ξ : ℝ} (hξ : 0 < ξ) :
    (retainedPrior β ξ).fst =
      heatLaw (β.snd.map (fun y => (Real.sqrt (1+ξ))⁻¹ • y)) (ξ/(1+ξ)) := by
  rw [retained_momentum_heat]
  let r := (Real.sqrt (1+ξ))⁻¹
  have hp : 0 < 1+ξ := by positivity
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  let f : E→E := fun y => r • y
  let g : E×E→E := fun z => z.1+Real.sqrt ξ • z.2
  let g' : E×E→E := fun z => z.1+Real.sqrt (ξ/(1+ξ)) • z.2
  have hf : Measurable f := measurable_const_smul r
  have hg : Measurable g := by unfold g; fun_prop
  have hg' : Measurable g' := by unfold g'; fun_prop
  have hs := Measure.map_prod_map β.snd (stdGaussian E) hf measurable_id
  rw [Measure.map_id] at hs
  change (((β.snd.prod (stdGaussian E)).map g).map f) =
    ((β.snd.map f).prod (stdGaussian E)).map g'
  rw [hs,Measure.map_map hf hg,Measure.map_map hg' (hf.prodMap measurable_id)]
  congr 1
  funext z
  have hcoef : r*Real.sqrt ξ = Real.sqrt (ξ/(1+ξ)) := by
    apply (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
    rw [mul_pow,Real.sq_sqrt hξ.le,Real.sq_sqrt (div_nonneg hξ.le hp.le),show r^2=(1+ξ)⁻¹ by
      unfold r; rw [inv_pow,Real.sq_sqrt hp.le]]
    ring
  change r • (z.1+Real.sqrt ξ • z.2) = r • z.1+Real.sqrt (ξ/(1+ξ)) • z.2
  rw [smul_add,smul_smul,hcoef]

theorem heatJoint_conditional_kl_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] {a v : ℝ} (ha : 0 < a) (hav : a ≤ v)
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hI : Integrable (fun z : E×E => ‖z.2‖^2) (heatJoint μ κ v)) :
    let K := ‖V 0‖+‖fderiv ℝ V 0‖+(L:ℝ)
    let R := |Real.log (prefactor E a)|+|Real.log (partition V)|+2*K
    (∫⁻ y, klDiv ((heatKernel v ∘ₖ κ) y) (gibbs V) ∂μ) ≤
      ENNReal.ofReal (R+2*K*(∫ z : E×E, ‖z.2‖^2 ∂heatJoint μ κ v)) := by
  intro K R
  let T := heatKernel v ∘ₖ κ
  let M := fun y : E => ∫ x, ‖x‖^2 ∂T y
  have hJ : heatJoint μ κ v = μ ⊗ₘ T := heatJoint_eq_compProd μ κ v
  rw [hJ] at hI
  have hCI := (Measure.integrable_compProd_iff hI.aestronglyMeasurable).1 hI
  have hM : Integrable M μ := by
    simpa only [M,Real.norm_of_nonneg (sq_nonneg _)] using hCI.2
  have hJmean : (∫ y, M y ∂μ) = ∫ z : E×E, ‖z.2‖^2 ∂heatJoint μ κ v := by
    rw [hJ,Measure.integral_compProd hI]
  have hk : 0 ≤ K := by unfold K; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : ∀ᵐ y ∂μ, klDiv (T y) (gibbs V) ≤ ENNReal.ofReal (R+2*K*M y) := by
    filter_upwards [hCI.1] with y hy
    change Integrable (fun x : E => ‖x‖^2) (T y) at hy
    have he : T y = heatLaw (κ y) v := heatKernel_comp_apply κ v y
    rw [he] at hy
    have hp : MemLp (id : E→E) 2 (heatLaw (κ y) v) :=
      (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hy
    obtain ⟨hF,hU⟩ := heat_kl_le_second (κ y) ha hav hV hLip hIV hp
    unfold M
    rw [he,← ENNReal.ofReal_toReal hF]
    exact ENNReal.ofReal_le_ofReal hU
  refine (lintegral_mono_ae hB).trans_eq ?_
  have hF : Integrable (fun y => R+2*K*M y) μ := (integrable_const R).add (hM.const_mul (2*K))
  have hn : 0 ≤ᵐ[μ] (fun y => R+2*K*M y) :=
    Eventually.of_forall fun y => add_nonneg hR
      (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hF hn]
  have hG := integral_add (integrable_const R (μ:=μ)) (hM.const_mul (2*K))
  change (∫ y, R+2*K*M y ∂μ) = (∫ _ : E, R ∂μ)+(∫ y, 2*K*M y ∂μ) at hG
  rw [hG,integral_const,probReal_univ,one_smul,integral_const_mul,hJmean]

theorem noisy_phase_kl_bound (β : Measure (E×E)) [IsProbabilityMeasure β]
    {b a ξ : ℝ} (hξ : 0 < ξ) (hb : 0 ≤ b) (ha : 0 < a) (hab : a ≤ b^2)
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hP : MemLp (id : E×E→E×E) 2 (noisyPhase β b ξ)) :
    let t := ξ/(1+ξ)
    let K := ‖V 0‖+‖fderiv ℝ V 0‖+(L:ℝ)
    let R := |Real.log (prefactor E a)|+|Real.log (partition V)|+2*K
    let R₀ := |Real.log (prefactor E t)|+|Real.log (partition (quadratic (E:=E) 1))|+2
    klDiv (noisyPhase β b ξ) ((gibbs V).prod (stdGaussian E)) ≤
      ENNReal.ofReal (R+R₀+(2*K+2)*(∫ z, ‖z‖^2 ∂noisyPhase β b ξ)) := by
  intro t K R R₀
  let P := noisyPhase β b ξ
  let ρ := retainedPrior β ξ
  let μ := ρ.fst
  let C := ρ.condKernel
  let T := heatKernel (b^2) ∘ₖ C
  let Q := heatJoint μ C (b^2)
  let γ := stdGaussian E
  let : IsProbabilityMeasure P := noisyPhase_probability β b ξ
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hQ : P.map Prod.swap = Q := noisyPhase_eq_heatJoint_retained β hb ξ
  have hQC : Q = μ ⊗ₘ T := heatJoint_eq_compProd μ C (b^2)
  have hE : P.snd = μ := by
    have hQ' : Q.fst = μ := by rw [hQC,Measure.fst_compProd]
    change (Q.map Prod.fst) = μ at hQ'
    rw [← hQ,Measure.map_map measurable_fst measurable_swap] at hQ'
    exact hQ'
  have hp : Integrable (fun z : E×E => ‖z‖^2) P := hP.integrable_norm_pow' (p:=2)
  have hX : Integrable (fun z : E×E => ‖z.1‖^2) P := by
    refine hp.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have hY : Integrable (fun z : E×E => ‖z.2‖^2) P := by
    refine hp.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  have hXM : Integrable (fun z : E×E => ‖z.2‖^2) Q := by
    rw [← hQ,integrable_map_measure (by fun_prop) measurable_swap.aemeasurable]
    exact hX
  have hYM : Integrable (fun y : E => ‖y‖^2) μ := by
    rw [← hE,show P.snd = P.map Prod.snd from rfl,
      integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
    exact hY
  have hMom := retained_momentum_is_heat β hξ
  let α := β.snd.map (fun y : E => (Real.sqrt (1+ξ))⁻¹ • y)
  have hAmeas : Measurable (fun y : E => (Real.sqrt (1+ξ))⁻¹ • y) := by fun_prop
  let : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff hAmeas.aemeasurable).2 inferInstance
  have ht : 0 < t := by unfold t; positivity
  change μ = heatLaw α t at hMom
  have hY2 : MemLp (id : E→E) 2 μ :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hYM
  have hq : ContDiff ℝ 1 (quadratic (E:=E) 1) := by
    change ContDiff ℝ 1 ((1/2:ℝ) • (fun x : E => ‖x‖^2))
    exact ContDiff.const_smul (1/2:ℝ) (contDiff_norm_sq ℝ (E:=E))
  have hD (x : E) : fderiv ℝ (quadratic 1) x = innerSL ℝ x := by
    unfold quadratic
    rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt,fderiv_norm_sq_apply]
    rw [two_nsmul,smul_add,← add_smul]
    norm_num
  have hLipQ : LipschitzWith 1 (fderiv ℝ (quadratic (E:=E) 1)) := by
    have hDF : fderiv ℝ (quadratic (E:=E) 1) = (innerSL ℝ : E→E→L[ℝ] ℝ) := funext hD
    rw [hDF]
    have hIso : Isometry (innerSL ℝ (E:=E)) := by
      apply Isometry.of_dist_eq
      intro x y
      simp only [dist_eq_norm,← map_sub,innerSL_apply_norm]
    exact hIso.lipschitzWith
  have hQzero : ‖quadratic (E:=E) 1 0‖+‖fderiv ℝ (quadratic (E:=E) 1) 0‖+((1:NNReal):ℝ)=1 := by
    rw [hD]
    simp [quadratic]
  obtain ⟨hγF,hγB⟩ := heat_kl_le_second α ht le_rfl hq hLipQ
    (quadratic_integrable one_pos) (hMom ▸ hY2)
  have hγ : klDiv μ γ ≤ ENNReal.ofReal (R₀+2*(∫ y : E, ‖y‖^2 ∂μ)) := by
    rw [hMom,show γ = gibbs (quadratic 1) from gaussian_eq_gibbs_quadratic,
      ← ENNReal.ofReal_toReal hγF]
    apply ENNReal.ofReal_le_ofReal
    simpa only [R₀,hQzero,mul_one] using hγB
  have hXKL := heatJoint_conditional_kl_bound μ C ha hab hV hLip hIV hXM
  have hJ : klDiv Q (γ.prod (gibbs V)) =
      klDiv μ γ + ∫⁻ y, klDiv (T y) (gibbs V) ∂μ := by
    rw [hQC,← Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    simp
  have hXX : (∫ z : E×E, ‖z.2‖^2 ∂Q) ≤ ∫ z, ‖z‖^2 ∂P := by
    rw [← hQ,integral_map measurable_swap.aemeasurable (by fun_prop)]
    exact integral_mono hX hp fun z => pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have hYY : (∫ y : E, ‖y‖^2 ∂μ) ≤ ∫ z, ‖z‖^2 ∂P := by
    rw [← hE,show P.snd = P.map Prod.snd from rfl,integral_map measurable_snd.aemeasurable (by fun_prop)]
    exact integral_mono hY hp fun z => pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  have hAll := add_le_add hγ hXKL
  have hk : 0 ≤ K := by unfold K; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hR0 : 0 ≤ R₀ := by unfold R₀; positivity
  have hf : 0 ≤ R₀+2*(∫ y : E, ‖y‖^2 ∂μ) :=
    add_nonneg hR0 (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
  have hf' : 0 ≤ R+2*K*(∫ z : E×E, ‖z.2‖^2 ∂Q) :=
    add_nonneg hR (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
  change _ ≤ ENNReal.ofReal (R₀+2*(∫ y : E, ‖y‖^2 ∂μ)) +
    ENNReal.ofReal (R+2*K*(∫ z : E×E, ‖z.2‖^2 ∂Q)) at hAll
  rw [← ENNReal.ofReal_add hf hf'] at hAll
  rw [← klDiv_swap P (gibbs V) γ,hQ,hJ]
  refine hAll.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [hYY,mul_le_mul_of_nonneg_left hXX (show 0 ≤ 2*K by positivity)]

end
end ColdStartV13.KineticSmoothedPhaseEntropy

#print axioms ColdStartV13.KineticSmoothedPhaseEntropy.noisy_phase_kl_bound
