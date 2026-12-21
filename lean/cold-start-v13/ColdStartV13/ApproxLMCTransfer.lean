/-
The Gaussian likelihood and cross-moment proofs are adapted from
Samplinglib / Auto-Sampling-Theory-In-Sleep (Apache-2.0),
AutoSamplingTheory/ExampleCases/SmoothedPicardHMC/GaussianKL.lean,
upstream commit 9af99ffa3ff281d016cd5ecac34ba4512ec144dd.
See docs/reuse/samplinglib/LICENSE and notices.
-/
import ColdStartV13.KLTransfer
import ColdStartV13.EventPinsker
import ColdStartV13.ProxEllipsoid
import ColdStartV13.ObservationLaw
import ColdStartV13.QuadraticRegularizationTV
import ColdStartV13.MoreauPartitionTV
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Exact-versus-implemented LMC law transfer

The added noise is the actual scaled standard Gaussian, independent
at each step. We compute the joint same-input-law KL from the
translated Gaussian density, then apply the finite joint chain rule
and data processing to the marginal laws. No assertion about mixing
of the exact LMC chain is needed for the implementation estimate.
-/

namespace ColdStartV13.ApproxLMCTransfer

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace BigOperators

noncomputable section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual kernel of a(x)+√τ Z, constructed from the independent
standard Gaussian and a deterministic copy of the state. -/
def gaussianStep (a : X → E) (τ : ℝ) : Kernel X E :=
  (Kernel.id ×ₖ Kernel.const X (stdGaussian E)).map
    (fun p : X × E => a p.1 + Real.sqrt τ • p.2)

theorem gaussianStep_apply (a : X → E) (ha : Measurable a) (τ : ℝ) (x : X) :
    gaussianStep a τ x = (stdGaussian E).map (fun z => a x+Real.sqrt τ • z) := by
  rw [gaussianStep, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem gaussianStep_markov (a : X → E) (ha : Measurable a) (τ : ℝ) :
    IsMarkovKernel (gaussianStep a τ) := by
  refine ⟨fun x => ?_⟩
  rw [gaussianStep_apply a ha]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

def gaussianJoint (μ : Measure X) (a : X → E) (τ : ℝ) : Measure (X × E) :=
  (μ.prod (stdGaussian E)).map (fun p => (p.1,a p.1+Real.sqrt τ • p.2))

theorem gaussianJoint_eq_compProd (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → E) (ha : Measurable a) (τ : ℝ) :
    gaussianJoint μ a τ = μ ⊗ₘ gaussianStep a τ := by
  have hκ := gaussianStep_markov a ha τ
  apply Measure.ext_of_lintegral
  intro f hf
  rw [gaussianJoint, lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
    Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro x
  rw [gaussianStep_apply a ha]
  have hf' : Measurable (fun y : E => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_map hf' (by fun_prop : Measurable (fun y : E => a x+Real.sqrt τ • y))).symm

private def fibreShift (a : X → E) (ha : Measurable a) : X × E ≃ᵐ X × E where
  toFun p := (p.1,a p.1+p.2)
  invFun p := (p.1,p.2-a p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : X × E => (p.1,a p.1+p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : X × E => (p.1,p.2-a p.1))
    fun_prop

private def gaussianConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : ℝ) : ℝ :=
  ((Real.sqrt (2*Real.pi*τ))⁻¹)^Module.finrank ℝ E

theorem gaussianJoint_density (μ : Measure X) [IsProbabilityMeasure μ]
    (a : X → E) (ha : Measurable a) {τ : ℝ} (hτ : 0 < τ) :
    gaussianJoint μ a τ = (μ.prod (volume : Measure E)).withDensity
      (fun p : X × E => ENNReal.ofReal
        (gaussianConstant E τ * Real.exp (-‖p.2-a p.1‖^2/(2*τ)))) := by
  let σ : E → E := fun z => Real.sqrt τ • z
  let q := fun z : E => ENNReal.ofReal (gaussianConstant E τ * Real.exp (-‖z‖^2/(2*τ)))
  let T := fibreShift a ha
  have hq : Measurable q := by fun_prop
  have hσ : Measurable σ := by unfold σ; fun_prop
  have hnoise : (stdGaussian E).map σ = (volume : Measure E).withDensity q :=
    map_sqrt_smul_stdGaussian_eq_withDensity τ hτ
  have hvol : (μ.prod (volume : Measure E)).map T = μ.prod volume := by
    have hmp := MeasurePreserving.skew_product (g := fun x z => a x+z)
      (MeasurePreserving.id μ) (by fun_prop)
      (Eventually.of_forall fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self
        (μ := (volume : Measure E)) (a x))
    exact hmp.map_eq
  have hmap : gaussianJoint μ a τ = (μ.prod ((stdGaussian E).map σ)).map T := by
    rw [← Measure.map_id (μ := μ), Measure.map_prod_map _ _ measurable_id hσ,
      Measure.map_map T.measurable (by fun_prop), Measure.map_id]
    rfl
  rw [hmap, hnoise, prod_withDensity_right hq,
    measurableEquiv_map_withDensity T _ (by fun_prop), hvol]
  rfl

def gaussianLogRatio (a b : X → E) (τ : ℝ) (w : X × E) : ℝ :=
  inner ℝ (a w.1-b w.1) (w.2-b w.1)/τ-‖a w.1-b w.1‖^2/(2*τ)

theorem gaussianJoint_likelihood (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {τ : ℝ} (hτ : 0 < τ) :
    gaussianJoint μ a τ = (gaussianJoint μ b τ).withDensity
      (fun w => ENNReal.ofReal (Real.exp (gaussianLogRatio a b τ w))) := by
  rw [gaussianJoint_density μ a ha hτ, gaussianJoint_density μ b hb hτ,
    ← withDensity_mul _ (by fun_prop) (by unfold gaussianLogRatio; fun_prop)]
  congr 1
  funext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by unfold gaussianConstant; positivity)]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  unfold gaussianLogRatio
  rw [show w.2-a w.1 = (w.2-b w.1)-(a w.1-b w.1) by abel,
    norm_sub_sq_real, real_inner_comm]
  field_simp
  ring

omit [MeasurableSpace X] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianLogRatio_pull (a b : X → E) {τ : ℝ} (hτ : 0 < τ)
    (x : X) (z : E) :
    gaussianLogRatio a b τ (x,a x+Real.sqrt τ • z) =
      ‖a x-b x‖^2/(2*τ) + inner ℝ (a x-b x) z/Real.sqrt τ := by
  unfold gaussianLogRatio
  rw [show a x+Real.sqrt τ • z-b x = (a x-b x)+Real.sqrt τ • z by abel,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have ht : τ = (Real.sqrt τ)^2 := (Real.sq_sqrt hτ.le).symm
  rw [ht, Real.sqrt_sq (Real.sqrt_nonneg τ)]
  field_simp
  ring

private theorem gaussian_cross_zero (μ : Measure X) [IsProbabilityMeasure μ]
    {c : X → E} (hc : Integrable c μ) :
    Integrable (fun w : X × E => inner ℝ (c w.1) w.2) (μ.prod (stdGaussian E)) ∧
    (∫ w : X × E, inner ℝ (c w.1) w.2 ∂μ.prod (stdGaussian E)) = 0 := by
  have hz : Integrable (fun z : E => z) (stdGaussian E) := IsGaussian.integrable_id
  have hi : Integrable (fun w : X × E => inner ℝ (c w.1) w.2) (μ.prod (stdGaussian E)) :=
    hc.op_fst_snd (by fun_prop) ⟨1, by intro x y; simpa using abs_real_inner_le_norm x y⟩ hz
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have h0 (x : X) : (∫ z : E, inner ℝ (c x) z ∂stdGaussian E) = 0 := by
    change (∫ z : E, (innerSL ℝ (c x)) z ∂stdGaussian E) = 0
    rw [(innerSL ℝ (c x)).integral_comp_comm hz]
    simp [integral_id_stdGaussian]
  simp only [h0, integral_zero]

/-- Exact joint KL, not a bound on a candidate scalar kernel formula.
Only squared displacement of the two Gaussian means is integrated. -/
theorem gaussianJoint_kl (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : X → E) (ha : Measurable a) (hb : Measurable b) {τ : ℝ} (hτ : 0 < τ)
    (h2 : Integrable (fun x => ‖a x-b x‖^2) μ) :
    klDiv (gaussianJoint μ a τ) (gaussianJoint μ b τ) =
      ENNReal.ofReal ((∫ x, ‖a x-b x‖^2 ∂μ)/(2*τ)) := by
  let F := fun w : X × E => (w.1,a w.1+Real.sqrt τ • w.2)
  let G := fun w : X × E => (w.1,b w.1+Real.sqrt τ • w.2)
  let A := gaussianJoint μ a τ
  let B := gaussianJoint μ b τ
  let ℓ := gaussianLogRatio a b τ
  let L := fun w => ENNReal.ofReal (Real.exp (ℓ w))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hℓ : Measurable ℓ := by unfold ℓ gaussianLogRatio; fun_prop
  have hL : Measurable L := hℓ.exp.ennreal_ofReal
  have hA : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have hB : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hab : A = B.withDensity L := gaussianJoint_likelihood μ a b ha hb hτ
  have hac : A ≪ B := by rw [hab]; exact withDensity_absolutelyContinuous _ _
  have hrn : A.rnDeriv B =ᵐ[B] L := by rw [hab]; exact Measure.rnDeriv_withDensity _ hL
  have hlog : llr A B =ᵐ[A] ℓ := by
    filter_upwards [hac.ae_eq hrn] with w hw
    simp only [llr, hw, L, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hdiff : Integrable (fun x => a x-b x) μ := by
    apply Integrable.mono' ((integrable_const (1 : ℝ)).add h2) (by fun_prop)
    filter_upwards with x
    change ‖a x-b x‖ ≤ 1+‖a x-b x‖^2
    nlinarith only [sq_nonneg (‖a x-b x‖-1)]
  obtain ⟨hc,hcz⟩ := gaussian_cross_zero μ hdiff
  have hpull : (fun w => ℓ (F w)) = fun w : X × E =>
      ‖a w.1-b w.1‖^2/(2*τ) + inner ℝ (a w.1-b w.1) w.2/Real.sqrt τ := by
    funext w
    exact gaussianLogRatio_pull a b hτ w.1 w.2
  have hip : Integrable (fun w => ℓ (F w)) (μ.prod (stdGaussian E)) := by
    rw [hpull]
    exact ((h2.comp_fst _).div_const _).add (hc.div_const _)
  have hiℓ : Integrable ℓ A :=
    (integrable_map_measure hℓ.aestronglyMeasurable hF.aemeasurable).mpr hip
  have hillr : Integrable (llr A B) A := hiℓ.congr hlog.symm
  have hfst : (∫ w : X × E, ‖a w.1-b w.1‖^2 ∂μ.prod (stdGaussian E)) =
      ∫ x, ‖a x-b x‖^2 ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := stdGaussian E) (fun x => ‖a x-b x‖^2)
  have hint : (∫ w, ℓ w ∂A) = (∫ x, ‖a x-b x‖^2 ∂μ)/(2*τ) := by
    rw [show A = (μ.prod (stdGaussian E)).map F from rfl,
      integral_map hF.aemeasurable hℓ.aestronglyMeasurable]
    change (∫ w, (fun w => ℓ (F w)) w ∂μ.prod (stdGaussian E)) = _
    rw [hpull, integral_add ((h2.comp_fst _).div_const _) (hc.div_const _),
      integral_div, integral_div, hcz, zero_div, add_zero, hfst]
  change klDiv A B = _
  rw [klDiv_of_ac_of_integrable hac hillr, integral_congr_ae hlog, hint]
  simp


/-- Parseval calculation also used in Samplinglib's StdGaussianMoment. -/
theorem stdGaussian_squared_norm :
    Integrable (fun x : E => ‖x‖^2) (stdGaussian E) ∧
      (∫ x : E, ‖x‖^2 ∂stdGaussian E) = Module.finrank ℝ E := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 IsGaussian.memLp_two_id
  let b := stdOrthonormalBasis ℝ E
  have hdir (i) : (∫ x : E, (inner ℝ (b i) x) ^ 2 ∂stdGaussian E) = 1 := by
    have hh := covarianceBilin_apply (μ := stdGaussian E)
      IsGaussian.memLp_two_id (b i) (b i)
    rw [covarianceBilin_stdGaussian] at hh
    change inner ℝ (b i) (b i) = _ at hh
    simpa [integral_id_stdGaussian, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, pow_two] using hh.symm
  have hL1 (i) : Integrable (fun x : E => (inner ℝ (b i) x) ^ 2)
      (stdGaussian E) := by
    apply hi.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := norm_inner_le_norm (𝕜 := ℝ) (b i) x
    rw [b.orthonormal.norm_eq_one, one_mul] at hb
    have hsq := (sq_le_sq₀ (norm_nonneg (inner ℝ (b i) x)) (norm_nonneg x)).2 hb
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  refine ⟨hi, ?_⟩
  calc
    (∫ x : E, ‖x‖ ^ 2 ∂stdGaussian E) =
        ∫ x : E, ∑ i, (inner ℝ (b i) x) ^ 2 ∂stdGaussian E := by
      apply integral_congr_ae
      filter_upwards with x
      simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
    _ = ∑ i, ∫ x : E, (inner ℝ (b i) x) ^ 2 ∂stdGaussian E :=
      integral_finsetSum _ (fun i _ => hL1 i)
    _ = Module.finrank ℝ E := by simp [hdir]

/-- Exact second moment of one centered Gaussian increment. -/
theorem gaussianStep_second_moment (μ : Measure X) [IsProbabilityMeasure μ]
    {a : X → E} (ha : Measurable a) {τ : ℝ} (hτ : 0 ≤ τ)
    (hI : Integrable (fun x => ‖a x‖^2) μ) :
    let μ' := gaussianStep a τ ∘ₘ μ
    Integrable (fun x : E => ‖x‖^2) μ' ∧
      (∫ x : E, ‖x‖^2 ∂μ') = (∫ x, ‖a x‖^2 ∂μ) + τ*(Module.finrank ℝ E : ℝ) := by
  intro μ'
  have hK := gaussianStep_markov a ha τ
  let T := fun w : X × E => a w.1+Real.sqrt τ • w.2
  have hT : Measurable T := by unfold T; fun_prop
  have hmap : μ' = (μ.prod (stdGaussian E)).map T := by
    change gaussianStep a τ ∘ₘ μ = _
    rw [← Measure.snd_compProd, ← gaussianJoint_eq_compProd μ a ha τ,
      gaussianJoint, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  have hA : Integrable a μ := by
    refine ((integrable_const (1:ℝ)).add hI).mono' ha.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖a x‖ ≤ 1+‖a x‖^2
    nlinarith only [sq_nonneg (‖a x‖-1)]
  obtain ⟨hc,hc0⟩ := gaussian_cross_zero μ hA
  obtain ⟨hσ,hσI⟩ := stdGaussian_squared_norm (E := E)
  have hnorm : (fun w => ‖T w‖^2) = fun w =>
      ‖a w.1‖^2 + ((2*Real.sqrt τ)*inner ℝ (a w.1) w.2 + τ*‖w.2‖^2) := by
    funext w
    change ‖a w.1+Real.sqrt τ • w.2‖^2 = _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hτ, real_inner_smul_right]
    ring
  have hA' : Integrable (fun w : X × E => ‖a w.1‖^2) (μ.prod (stdGaussian E)) :=
    hI.comp_fst _
  have hz : Integrable (fun w : X × E => ‖w.2‖^2) (μ.prod (stdGaussian E)) :=
    hσ.comp_snd μ
  have hC' := hc.const_mul (2*Real.sqrt τ)
  have hZ' := hz.const_mul τ
  have hnormI : Integrable (fun w => ‖T w‖^2) (μ.prod (stdGaussian E)) := by
    rw [hnorm]
    exact hA'.add (hC'.add hZ')
  have hNormM : AEStronglyMeasurable (fun x : E => ‖x‖^2) μ' := by fun_prop
  rw [hmap] at hNormM ⊢
  refine ⟨(integrable_map_measure hNormM hT.aemeasurable).mpr hnormI, ?_⟩
  rw [integral_map hT.aemeasurable hNormM]
  change (∫ w, (fun w => ‖T w‖^2) w ∂μ.prod (stdGaussian E)) = _
  have hsum : Integrable (fun w : X × E => 2*Real.sqrt τ*inner ℝ (a w.1) w.2 + τ*‖w.2‖^2)
      (μ.prod (stdGaussian E)) := hC'.add hZ'
  rw [hnorm, integral_add hA' hsum, integral_add hC' hZ',
    integral_const_mul, integral_const_mul, hc0, mul_zero, zero_add]
  have hfst := integral_fun_fst (μ := μ) (ν := stdGaussian E) (fun x => ‖a x‖^2)
  have hsnd := integral_fun_snd (μ := μ) (ν := stdGaussian E) (fun z => ‖z‖^2)
  simp only [hfst, hsnd, hσI, probReal_univ, one_smul]

section LMC

def eulerMean (g : E → E) (h : ℝ) (x : E) : E := x-h • g x

abbrev lmcStep (g : E → E) (h : ℝ) : Kernel E E := gaussianStep (eulerMean g h) (2*h)

theorem lmcStep_markov (g : E → E) (hg : Measurable g) (h : ℝ) :
    IsMarkovKernel (lmcStep g h) :=
  gaussianStep_markov _ (by unfold eulerMean; fun_prop) _

def lmcLaw (g : E → E) (h : ℝ) : ℕ → Measure E
  | 0 => stdGaussian E
  | n+1 => lmcStep g h ∘ₘ lmcLaw g h n

theorem lmcLaw_probability (g : E → E) (hg : Measurable g) (h : ℝ) (n : ℕ) :
    IsProbabilityMeasure (lmcLaw g h n) := by
  have hκ := lmcStep_markov g hg h
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (stdGaussian E))
  | succ n ih =>
    change IsProbabilityMeasure (lmcStep g h ∘ₘ lmcLaw g h n)
    infer_instance

/-- The exact Gaussian KL cost h/4 times squared gradient error on
the exact comparison law, in the orientation used by the manuscript. -/
theorem lmc_joint_kl (μ : Measure E) [IsProbabilityMeasure μ]
    {g b : E → E} (hg : Measurable g) (hb : Measurable b) {h : ℝ} (hh : 0 < h)
    (hI : Integrable (fun x => ‖g x-b x‖^2) μ) :
    klDiv (μ ⊗ₘ lmcStep g h) (μ ⊗ₘ lmcStep b h) =
      ENNReal.ofReal ((h/4)*∫ x, ‖g x-b x‖^2 ∂μ) := by
  have hg' : Measurable (eulerMean g h) := by unfold eulerMean; fun_prop
  have hb' : Measurable (eulerMean b h) := by unfold eulerMean; fun_prop
  have he : (fun x => ‖eulerMean g h x-eulerMean b h x‖^2) =
      fun x => h^2*‖g x-b x‖^2 := by
    funext x
    rw [show eulerMean g h x-eulerMean b h x = -h • (g x-b x) by unfold eulerMean; module,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [← gaussianJoint_eq_compProd μ _ hg', ← gaussianJoint_eq_compProd μ _ hb',
    gaussianJoint_kl μ _ _ hg' hb' (by positivity)
      (show Integrable (fun x => ‖eulerMean g h x-eulerMean b h x‖^2) μ by
        rw [he]; exact hI.const_mul _),
    he, integral_const_mul]
  congr 1
  field_simp
  ring

theorem lmcLaw_second_moment (g : E → E) (hg : Measurable g) {h : ℝ} (hh : 0 < h)
    (hcontract : ∀ x, ‖eulerMean g h x‖ ≤ ‖x‖) (n : ℕ) :
    Integrable (fun x : E => ‖x‖^2) (lmcLaw g h n) ∧
    (∫ x : E, ‖x‖^2 ∂lmcLaw g h n) ≤ (Module.finrank ℝ E : ℝ)*(1+2*h*n) := by
  let d : ℝ := Module.finrank ℝ E
  have hg' : Measurable (eulerMean g h) := by unfold eulerMean; fun_prop
  induction n with
  | zero =>
    have ⟨hI,hE⟩ := stdGaussian_squared_norm (E:=E)
    exact ⟨hI, by simpa only [lmcLaw, Nat.cast_zero, mul_zero, add_zero, mul_one] using hE.le⟩
  | succ n ih =>
    let μ := lmcLaw g h n
    have hμ := lmcLaw_probability g hg h n
    have hn (x : E) : ‖eulerMean g h x‖^2 ≤ ‖x‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcontract x) _
    have hI : Integrable (fun x => ‖eulerMean g h x‖^2) μ := by
      refine ih.1.mono' ((continuous_norm.pow 2).measurable.comp hg').aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        simpa only [Real.norm_of_nonneg (sq_nonneg ‖eulerMean g h x‖)] using hn x
    have ⟨hI',hE'⟩ := gaussianStep_second_moment μ hg' (show 0 ≤ 2*h by positivity) hI
    refine ⟨hI', ?_⟩
    rw [Nat.cast_succ]
    change (∫ x, ‖x‖^2 ∂(gaussianStep (eulerMean g h) (2*h) ∘ₘ μ)) ≤ d*(1+2*h*(n+1))
    rw [hE']
    have hmono := (integral_mono hI ih.1 hn).trans ih.2
    nlinarith only [hmono]


/-- The finite exact-to-implementation KL budget, followed by sharp
event Pinsker. The approximation need not be contractive. -/
theorem lmc_tv_of_relative_gradient_error {g b : E → E} (hg : Measurable g) (hb : Measurable b)
    {h ell : ℝ} (hh : 0 < h) (_hell : 0 ≤ ell)
    (hcontract : ∀ x, ‖eulerMean g h x‖ ≤ ‖x‖)
    (herr : ∀ x, ‖g x-b x‖ ≤ ell*(1+‖x‖)) (N : ℕ) :
    let d : ℝ := Module.finrank ℝ E
    TVTransfer.eventTV (lmcLaw g h N) (lmcLaw b h N) ≤
      Real.sqrt ((h*(N:ℝ)*ell^2/4)*(1+d*(1+2*h*N))) := by
  intro d
  let U := 1+d*(1+2*h*N)
  let c := (h*ell^2/2)*U
  have hU : 0 ≤ U := by dsimp only [U,d]; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hprob (i : ℕ) := lmcLaw_probability g hg h i
  have hproba (i : ℕ) := lmcLaw_probability b hb h i
  have hkg := lmcStep_markov g hg h
  have hkb := lmcStep_markov b hb h
  have hsecond (i : ℕ) := lmcLaw_second_moment g hg hh hcontract i
  have herrI (i : ℕ) : Integrable (fun x => ‖g x-b x‖^2) (lmcLaw g h i) := by
    have hp := hprob i
    have hd (x : E) : ‖g x-b x‖^2 ≤ (2*ell^2)*(1+‖x‖^2) := by
      have he := pow_le_pow_left₀ (norm_nonneg _) (herr x) 2
      rw [mul_pow] at he
      have hsq : (1+‖x‖)^2 ≤ 2*(1+‖x‖^2) := by nlinarith only [sq_nonneg (‖x‖-1)]
      nlinarith only [he, mul_le_mul_of_nonneg_left hsq (sq_nonneg ell)]
    refine (((integrable_const (1:ℝ)).add (hsecond i).1).const_mul (2*ell^2)).mono'
      (by fun_prop) (Eventually.of_forall fun x => ?_)
    simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg ‖g x-b x‖)] using hd x
  have hErrSum (i : ℕ) (hi : i ≤ N) :
      (∫ x, ‖g x-b x‖^2 ∂lmcLaw g h i) ≤ (2*ell^2)*U := by
    have hp := hprob i
    have hI' : Integrable (fun x : E => (2*ell^2)*(1+‖x‖^2)) (lmcLaw g h i) :=
      ((integrable_const (1:ℝ)).add (hsecond i).1).const_mul _
    refine (integral_mono (herrI i) hI' (fun x => ?_)).trans ?_
    · have he := pow_le_pow_left₀ (norm_nonneg _) (herr x) 2
      rw [mul_pow] at he
      have hsq : (1+‖x‖)^2 ≤ 2*(1+‖x‖^2) := by nlinarith only [sq_nonneg (‖x‖-1)]
      nlinarith only [he, mul_le_mul_of_nonneg_left hsq (sq_nonneg ell)]
    · rw [integral_const_mul, integral_add (integrable_const _) (hsecond i).1,
        integral_const, probReal_univ, one_smul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
      have hd : 0 ≤ d := by dsimp only [d]; positivity
      dsimp only [U]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
        (show 0 ≤ 2*h by positivity)) hd
      nlinarith only [(hsecond i).2, hm]
  have hjoint (i : ℕ) (hi : i ≤ N) :
      klDiv (lmcLaw g h i ⊗ₘ lmcStep g h) (lmcLaw g h i ⊗ₘ lmcStep b h) ≤ ENNReal.ofReal c := by
    have hp := hprob i
    rw [lmc_joint_kl _ hg hb hh (herrI i)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (hErrSum i hi) (by positivity)).trans_eq (by
      dsimp only [c]; ring)
  have hKL (i : ℕ) (hi : i ≤ N) :
      klDiv (lmcLaw g h i) (lmcLaw b h i) ≤ ENNReal.ofReal ((i:ℝ)*c) := by
    induction i with
    | zero => simp [lmcLaw]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have hp := hprob i
      have hp' := hproba i
      have hk := KLTransfer.klStep (lmcLaw g h i) (lmcLaw b h i) (lmcStep g h) (lmcStep b h)
      change klDiv (lmcStep g h ∘ₘ lmcLaw g h i) (lmcStep b h ∘ₘ lmcLaw b h i) ≤ _
      refine hk.trans ((add_le_add (ih hi') (hjoint i hi')).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (i:ℝ)*c) hc, Nat.cast_succ]
      congr 1
      ring
  have hP := hprob N
  have hQ := hproba N
  have ht := TVTransfer.eventTV_le_sqrt_of_klDiv_le (by positivity) (hKL N le_rfl)
  refine ht.trans_eq ?_
  congr 1
  dsimp only [c,U]
  ring

open ConvexAnalysis

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exact Moreau LMC drift is norm-nonincreasing at step size
h≤1: it is a convex combination of x and its true proximal point. -/
theorem moreau_euler_contract {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ y, V 0 ≤ V y) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    ∀ x, ‖eulerMean (gradient W) h x‖ ≤ ‖x‖ := by
  intro W _ x
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := prox (fun z => (V z : EReal)) x
  have hg : gradient W x = x-p := (MoreauFallback.unit_moreau_finite V hV hD.continuous x).gradient
  have hpn : ‖p‖ ≤ ‖x‖ := ProxEllipsoid.unit_prox_norm_le hV hD h0 x
  have he : eulerMean (gradient W) h x = (1-h) • x + h • p := by
    unfold eulerMean
    rw [hg]
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hh'), Real.norm_of_nonneg hh]
  nlinarith only [mul_le_mul_of_nonneg_left hpn hh]

theorem moreau_gradient_measurable {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V) (hc : Continuous V) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    Measurable (gradient W) := by
  intro W _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ConvexFun (fun y : E => (V y : EReal)) := convexFun_coe_iff.mpr hV
  have hl : LowerSemicontinuous (fun y : E => (V y : EReal)) :=
    (continuous_coe_real_ereal.comp hc).lowerSemicontinuous
  have hp : IsProper (fun y : E => (V y : EReal)) :=
    ⟨fun _ => EReal.bot_lt_coe _, ⟨0,EReal.coe_lt_top _⟩⟩
  exact (MoreauFallback.unit_gradient_lipschitz _ hf hl hp).continuous.measurable

/-- Source polynomial schedule: the full implementation budget is
already ≤δ² if hN≤B u⁹, d≤u, and the residual multiplier is at most
δ/(B u¹⁰). These are arithmetic bounds, not mixing assumptions. -/
theorem fallback_schedule_budget {h ell δ B u d : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hell : 0 ≤ ell) (_hδ : 0 ≤ δ) (hB : 1 ≤ B) (hu : 1 ≤ u)
    (hd : 0 ≤ d) (hdu : d ≤ u)
    (hT : h*N ≤ B*u^9) (hscale : ell*B*u^10 ≤ δ) :
    (h*(N:ℝ)*ell^2/4)*(1+d*(1+2*h*N)) ≤ δ^2 := by
  let T := h*(N:ℝ)
  have hT₀ : 0 ≤ T := by unfold T; positivity
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hu9 : 1 ≤ u^9 := one_le_pow₀ hu
  have hu10 : u ≤ u^10 := by
    rw [show (10:ℕ) = 9+1 by decide, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu9 hu₀
  have hinner : 1+d*(1+2*T) ≤ 4*B*u^10 := by
    have h1 := mul_le_mul_of_nonneg_right hdu (show 0 ≤ 1+2*T by positivity)
    have h2 := mul_le_mul_of_nonneg_left hT hu₀
    have h3 : u*u^9 = u^10 := by ring
    have hu1 : 1 ≤ u^10 := hu.trans hu10
    have h4 := mul_le_mul_of_nonneg_right hB (show 0 ≤ u^10 by positivity)
    rw [one_mul] at h4
    nlinarith only [h1,h2,h3,h4,hu1,hu10]
  have h1 := mul_le_mul hT hinner (show 0 ≤ 1+d*(1+2*T) by positivity)
    (show 0 ≤ B*u^9 by positivity)
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ ell*B*u^10) hscale 2
  have h3 := mul_le_mul_of_nonneg_right hu (show 0 ≤ u^19 by positivity)
  have h4 : u^20 = u^19*u := by ring
  have h5 : (B*u^9)*(4*B*u^10) ≤ 4*B^2*u^20 := by
    rw [show B*u^9*(4*B*u^10) = (4*B^2)*u^19 by ring, h4]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [one_mul, mul_comm u (u^19)] using h3
  have h6 := mul_le_mul_of_nonneg_left (h1.trans h5)
    (show 0 ≤ ell^2/4 by positivity)
  rw [show h*(N:ℝ)*ell^2/4*(1+d*(1+2*h*N)) =
    T*ell^2/4*(1+d*(1+2*T)) by dsimp only [T]; ring]
  nlinarith only [h2,h6]

def fallbackR (d δ : ℝ) : ℝ := 320*d*Real.sqrt d*(d/δ)
def fallbackChi (d δ : ℝ) : ℝ := 1+(fallbackR d δ)^2/δ
def fallbackN (C' d δ h u : ℝ) : ℕ := ⌈C'*fallbackChi d δ*u/h⌉₊

theorem fallbackTime_bound {C' d δ h u K : ℝ} (hC : 0 ≤ C') (hD : 0 ≤ d) (hdu : d ≤ u)
    (hδ : 0 < δ) (hh : 0 < h) (hh' : h ≤ 1) (hu : 1 ≤ u) (hK : 0 ≤ K)
    (hδu : δ⁻¹ ≤ K*u) :
    let B : ℝ := C'*(1+102400*K^3)+1
    1 ≤ B ∧ h*(fallbackN C' d δ h u : ℝ) ≤ B*u^9 := by
  let B : ℝ := C'*(1+102400*K^3)+1
  intro _
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hu8 : 1 ≤ u^8 := one_le_pow₀ hu
  have hu9 : 1 ≤ u^9 := one_le_pow₀ hu
  have hχ0 : 0 ≤ fallbackChi d δ := by unfold fallbackChi; positivity
  have hχ : fallbackChi d δ ≤ (1+102400*K^3)*u^8 := by
    have hEq : fallbackChi d δ=1+102400*d^5*(δ⁻¹)^3 := by
      unfold fallbackChi fallbackR
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD]
      field_simp [hδ.ne']
      ring
    rw [hEq]
    have hA := pow_le_pow_left₀ hD hdu 5
    have hB := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδu 3
    have hc := mul_le_mul hA hB (by positivity : 0 ≤ (δ⁻¹)^3) (by positivity : 0 ≤ u^5)
    rw [show u^5*(K*u)^3 = K^3*u^8 by ring] at hc
    nlinarith only [hc,hu8]
  have hn := Nat.ceil_lt_add_one (show 0 ≤ C'*fallbackChi d δ*u/h by positivity)
  change 1 ≤ B ∧ h*(fallbackN C' d δ h u : ℝ) ≤ B*u^9
  refine ⟨by unfold B; linarith only [show 0 ≤ C'*(1+102400*K^3) by positivity],?_⟩
  have hcap : h*(fallbackN C' d δ h u : ℝ) ≤ C'*fallbackChi d δ*u+1 := by
    unfold fallbackN
    calc
      _ ≤ h*(C'*fallbackChi d δ*u/h+1) := mul_le_mul_of_nonneg_left hn.le hh.le
      _ = C'*fallbackChi d δ*u+h := by field_simp [hh.ne']
      _ ≤ _ := by linarith only [hh']
  apply hcap.trans
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ hu₀) hC
  unfold B
  nlinarith only [hm,hu9]

theorem fallbackTolerance {u B K δ : ℝ} (hu : 2 ≤ u) (hB : 0 ≤ B)
    (_hK : 0 < K) (hδ : 0 < δ) (hδu : δ⁻¹ ≤ K*u) (c : ℕ) (hc : B*K ≤ (2:ℝ)^c) :
    let ell := (u^(c+11))⁻¹
    0 < ell ∧ ell ≤ 1 ∧ ell*B*u^10 ≤ δ := by
  intro ell
  have hu₀ : 0 < u := by linarith
  have hu₁ : 1 ≤ u := by linarith
  refine ⟨inv_pos.mpr (pow_pos hu₀ _),inv_le_one_of_one_le₀ (one_le_pow₀ hu₁),?_⟩
  have hBu := hc.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu c)
  have hden := mul_le_mul_of_nonneg_right hBu (show 0 ≤ u^11 by positivity)
  rw [← pow_add] at hden
  have huKδ : 1 ≤ K*u*δ := by
    have hx := mul_le_mul_of_nonneg_right hδu hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at hx
  have h2 := mul_le_mul_of_nonneg_right hden hδ.le
  have hnum : B*u^10 ≤ δ*u^(c+11) := by
    have relax := mul_le_mul_of_nonneg_left huKδ (show 0 ≤ B*u^10 by positivity)
    nlinarith only [relax,h2]
  have hr : ell*B*u^10 = (B*u^10)/u^(c+11) := by dsimp only [ell]; rw [div_eq_mul_inv]; ring
  rw [hr]
  exact (div_le_iff₀ (pow_pos hu₀ _)).2 hnum

def fallbackH (cstep d δ : ℝ) : ℝ := cstep*δ^2/(d*fallbackChi d δ)

theorem fallback_stepSize {cstep d δ : ℝ} (hc : 0 < cstep) (hc' : cstep ≤ 1)
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    0 < fallbackH cstep d δ ∧ fallbackH cstep d δ ≤ 1 := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hχ : 1 ≤ fallbackChi d δ := by
    unfold fallbackChi
    exact le_add_of_nonneg_right (by positivity)
  have hχ' : 0 < fallbackChi d δ := zero_lt_one.trans_le hχ
  unfold fallbackH
  refine ⟨by positivity, (div_le_iff₀ (mul_pos hd' hχ')).2 ?_⟩
  have hδ2 := pow_le_pow_left₀ hδ.le hδ' 2
  have hnum := mul_le_mul hc' hδ2 (by positivity : 0 ≤ δ^2) (by norm_num : (0:ℝ) ≤ 1)
  have hden := mul_le_mul hd hχ (by norm_num : (0:ℝ) ≤ 1) hd'.le
  have hnum' : cstep*δ^2 ≤ 1 := by simpa only [one_pow,one_mul] using hnum
  exact hnum'.trans (by simpa only [one_mul] using hden)

/-- Actual fallback gradient approximation under the binary/source
error schedule, without any claim about exact-chain mixing. -/
theorem v13_lmc_implementation_tv {V : E → ℝ} (hV : ConvexOn ℝ Set.univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ y, V 0 ≤ V y)
    {h ell δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hell : 0 ≤ ell) (hδ : 0 ≤ δ)
    (b : E → E) (hb : Measurable b) (N : ℕ)
    (herr : ∀ x, ‖(x-prox (fun z => (V z : EReal)) x)-b x‖ ≤ ell*(1+‖x‖))
    (hbudget : (h*(N:ℝ)*ell^2/4)*(1+(Module.finrank ℝ E : ℝ)*(1+2*h*N)) ≤ δ^2) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    TVTransfer.eventTV (lmcLaw (gradient W) h N) (lmcLaw b h N) ≤ δ := by
  intro W _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hg : Measurable (gradient W) := moreau_gradient_measurable hV hD.continuous
  have hc : ∀ x, ‖eulerMean (gradient W) h x‖ ≤ ‖x‖ := moreau_euler_contract hV hD h0 hh.le hh'
  have he (x : E) : ‖gradient W x-b x‖ ≤ ell*(1+‖x‖) := by
    rw [(MoreauFallback.unit_moreau_finite V hV hD.continuous x).gradient]
    exact herr x
  exact (lmc_tv_of_relative_gradient_error hg hb hh hell hc he N).trans
    ((Real.sqrt_le_sqrt hbudget).trans_eq (Real.sqrt_sq hδ))

section ActualProxSearch

open ProxEllipsoid

variable [CompleteSpace E]

omit [CompleteSpace E] in
private theorem clm_apply_measurable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
    {A : E → (E →L[ℝ] K)} {v : E → E}
    (hA : Measurable A) (hv : Measurable v) : Measurable (fun x => A x (v x)) :=
  (isBoundedBilinearMap_apply (𝕜:=ℝ) (F:=K)).continuous.measurable.comp (hA.prodMk hv)

omit [BorelSpace E] [CompleteSpace E] in
private theorem clm_comp_measurable {A B : E → (E →L[ℝ] E)}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x => (A x).comp (B x)) :=
  (isBoundedBilinearMap_comp (𝕜:=ℝ) (G:=E)).continuous.measurable.comp (hA.prodMk hB)

theorem ellipsoid_step_measurable {Y : E → Ellipsoid E} {g : E → E}
    (hY : Measurable fun x => (Y x).center) (hA : Measurable fun x => (Y x).factor)
    (hg : Measurable g) :
    Measurable (fun x => ((Y x).step (g x)).center) ∧
    Measurable (fun x => ((Y x).step (g x)).factor) := by
  let d : ℝ := Module.finrank ℝ E
  let u := fun x => (Y x).direction (g x)
  have hadj : Continuous (fun A : E →L[ℝ] E => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hq : Measurable (fun x => (Y x).factor.adjoint (g x)) :=
    clm_apply_measurable (hadj.measurable.comp hA) hg
  have hu : Measurable u := by
    unfold u Ellipsoid.direction
    exact hq.norm.inv.smul hq
  have hinner : Measurable (fun x => innerSL ℝ (u x)) :=
    (innerSL ℝ).continuous.measurable.comp hu
  have hrank : Measurable (fun x => rankOne ℝ (u x) (u x)) :=
    (isBoundedBilinearMap_smulRight (𝕜:=ℝ) (F:=E)).continuous.measurable.comp (hinner.prodMk hu)
  have hax : Measurable (fun x => axialMap (u x) (cutAlpha d) (centralBeta d)) := by
    unfold axialMap
    have hrank' : Measurable fun x => (centralBeta d-cutAlpha d) • rankOne ℝ (u x) (u x) := by
      exact ((continuous_const_smul (centralBeta d-cutAlpha d)).measurable.comp hrank)
    exact measurable_const.add hrank' 
  exact ⟨hY.sub (measurable_const.smul (clm_apply_measurable hA hu)), clm_comp_measurable hA hax⟩

theorem ellipsoid_search_measurable {g : E → E} (hg : Measurable g) {eta : E → ℝ}
    (hη : Measurable eta) {fallback : E → E} (hf : Measurable fallback)
    {Y : E → Ellipsoid E} (hc : Measurable fun x => (Y x).center)
    (hA : Measurable fun x => (Y x).factor) (k : ℕ) :
    Measurable fun x => ((Ellipsoid.search (fun y => g y + (y-x)) (eta x) k (Y x)).2).getD (fallback x) := by
  classical
  induction k generalizing Y with
  | zero =>
    have hG : Measurable fun x => g (Y x).center + ((Y x).center-x) :=
      (hg.comp hc).add (hc.sub measurable_id)
    have he : Measurable (fun x => if ‖g (Y x).center+((Y x).center-x)‖ ≤ eta x then
        (Y x).center else fallback x) :=
      hc.ite (measurableSet_le hG.norm hη) hf
    convert he using 1
    funext x
    by_cases h : ‖g (Y x).center + ((Y x).center-x)‖ ≤ eta x <;> simp [Ellipsoid.search,h]
  | succ k ih =>
    let G : E → E := fun x => g (Y x).center + ((Y x).center-x)
    let Y' := fun x => (Y x).step (G x)
    have hG : Measurable G := (hg.comp hc).add (hc.sub measurable_id)
    have ⟨hc',hA'⟩ := ellipsoid_step_measurable hc hA hG
    have htail := ih (Y:=Y') hc' hA'
    have hbranches : Measurable (fun x => if ‖G x‖ ≤ eta x then (Y x).center else
        ((Ellipsoid.search (fun y => g y + (y-x)) (eta x) k (Y' x)).2).getD (fallback x)) :=
      hc.ite (measurableSet_le hG.norm hη) htail
    convert hbranches using 1
    funext x
    by_cases h : ‖G x‖ ≤ eta x <;> simp [Ellipsoid.search, G, Y', h, show G x = g (Y x).center+((Y x).center-x) from rfl] at *


def proximalSearchFuel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) : ℕ :=
  let d := Module.finrank ℝ E
  2*(d+1)*d*(j+1)

def proximalSearchDrift (V : E → ℝ) (ell : ℝ) (j : ℕ) (x : E) : E :=
  x - ((Ellipsoid.search (fun y => gradient V y + (y-x)) (ell*(1+‖x‖))
    (proximalSearchFuel E j) (Ellipsoid.start (2*(1+‖x‖)))).2).getD x

theorem proximalSearchDrift_measurable {V : E → ℝ} (hg : Measurable (gradient V))
    (ell : ℝ) (j : ℕ) : Measurable (proximalSearchDrift V ell j) := by
  unfold proximalSearchDrift
  apply measurable_id.sub
  exact ellipsoid_search_measurable hg (by fun_prop) measurable_id
    (by change Measurable fun _ : E => (0 : E); exact measurable_const)
    (by change Measurable fun x : E => (2*(1+‖x‖)) • ContinuousLinearMap.id ℝ E; fun_prop) _

open ConvexAnalysis Set

/-- Every input uses the very same query cap because numerator and
stopping tolerance have the same factor (1+‖x‖). -/
theorem proximalSearchDrift_error {V : E → ℝ} (hV : ConvexOn ℝ univ V)
    (hD : Differentiable ℝ V) (hm : ∀ x, V 0 ≤ V x)
    {L L₀ ell : ℝ} (hL : 1 ≤ L) (hLL : L₀+1 ≤ L)
    (hLip : ∀ y z, ‖gradient V y-gradient V z‖ ≤ L₀*‖y-z‖)
    (hd : 1 ≤ Module.finrank ℝ E) (he : 0 < ell) (he' : ell ≤ 1)
    (j : ℕ) (hj : 2*L^2/ell ≤ (2:ℝ)^j) (x : E) :
    ‖(x-prox (fun z => (V z : EReal)) x)-proximalSearchDrift V ell j x‖ ≤ ell*(1+‖x‖) := by
  let a := 1+‖x‖
  have ha : 0 < a := by dsimp only [a]; positivity
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hη : 0 < ell*a := mul_pos he ha
  have hη' : ell*a ≤ a := mul_le_of_le_one_left ha.le he'
  have hj' : 2*a/(ell*a/L^2) ≤ (2:ℝ)^j := by
    convert hj using 1
    field_simp [he.ne',ha.ne',hL'.ne']
  obtain ⟨_,y,hy,herr⟩ := v13_approx_prox_search hV hD hm hL hLL hLip hd x hη hη' j hj'
  unfold proximalSearchDrift
  rw [show (Ellipsoid.search (fun y => gradient V y + (y-x)) (ell*(1+‖x‖))
    (proximalSearchFuel E j) (Ellipsoid.start (2*(1+‖x‖)))).2 = some y by exact hy,
    Option.getD_some, norm_sub_rev]
  exact herr

/-- Implementation estimate for the actual stopped ellipsoid search,
not a hypothetical measurable approximation. -/
theorem v13_search_lmc_implementation_tv {V : E → ℝ} (hV : ConvexOn ℝ univ V)
    (hD : Differentiable ℝ V) (h0 : ∀ x, V 0 ≤ V x)
    {L ell δ h : ℝ} {L₀ : ℝ≥0} (hL : 1 ≤ L) (hLL : (L₀:ℝ)+1 ≤ L)
    (hLip : LipschitzWith L₀ (gradient V)) (hd : 1 ≤ Module.finrank ℝ E)
    (he : 0 < ell) (he' : ell ≤ 1) (hδ : 0 ≤ δ) (hh : 0 < h) (hh' : h ≤ 1)
    (j N : ℕ) (hj : 2*L^2/ell ≤ (2:ℝ)^j)
    (hbudget : (h*(N:ℝ)*ell^2/4)*(1+(Module.finrank ℝ E : ℝ)*(1+2*h*N)) ≤ δ^2) :
    let W := fun y => (moreauEnvelope 1 (fun z => (V z : EReal)) y).toReal
    TVTransfer.eventTV (lmcLaw (gradient W) h N) (lmcLaw (proximalSearchDrift V ell j) h N) ≤ δ :=
  v13_lmc_implementation_tv hV hD h0 hh hh' he.le hδ
    (proximalSearchDrift V ell j) (proximalSearchDrift_measurable hLip.continuous.measurable ell j)
    N (proximalSearchDrift_error hV hD h0 hL hLL (lipschitzWith_iff_norm_sub_le.mp hLip)
      hd he he' j hj) hbudget

end ActualProxSearch


section Rounded

open GibbsCurvature


/-- Full TV accounting for the normalized fallback and any measurable
coordinate readout. The only comparison-law input is the exact LMC
endpoint mixing guarantee. The Gibbs laws here are the actual normalized
potentials from Proposition (condition). -/
theorem v13_lmc_rounded_readout {F : Type*} [MeasurableSpace F] (f : E → F) (hf : Measurable f)
    {H : E → ℝ} {m : ℝ} (hH : StrongConvexOn Set.univ m H) (hm : 0 < m)
    (hD : Differentiable ℝ H) (hH₀ : H 0 = 0) (hn : ∀ x, 0 ≤ H x)
    (hd : 1 ≤ Module.finrank ℝ E) (z : E) {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6)
    (hR : 0 < R)
    (hin : ∀ x, ‖x-z‖ ≤ (Module.finrank ℝ E : ℝ)/δ → H x ≤ (Module.finrank ℝ E : ℝ))
    (hout : ∀ x, H x ≤ (Module.finrank ℝ E : ℝ) → ‖x‖ ≤ R)
    {h ell : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hell : 0 ≤ ell)
    (b : E → E) (hb : Measurable b) (N : ℕ)
    (hbudget : (h*(N:ℝ)*ell^2/4)*(1+(Module.finrank ℝ E : ℝ)*(1+2*h*N)) ≤ δ^2) :
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    let W := fun y => (moreauEnvelope 1 (fun x => (V x : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    (∀ x, ‖(x-prox (fun y => (V y : EReal)) x)-b x‖ ≤ ell*(1+‖x‖)) →
    TVTransfer.eventTV (lmcLaw (gradient W) h N) (gibbs W) ≤ δ →
    TVTransfer.eventTV ((lmcLaw b h N).map f) ((gibbs H).map f) ≤ (45/2)*δ := by
  intro V W _ herr hmix
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hHC : Continuous H := hD.continuous
  have hHcv := strongConvexOn_zero.mp (hH.mono hm.le)
  have hmode (x : E) : H 0 ≤ H x := hH₀.symm ▸ hn x
  have hHZ := gibbs_integrable_of_mode hm hH hHC 0 hmode
  have hHprob := gibbs_probability hHZ
  have hHV := QuadraticRegularizationTV.v13_quadratic_regularization_tv hHcv hH₀ hn hHC
    hHZ hd hR hδ.le hout
  have hVW := MoreauPartitionTV.v13_rounded_moreau_partition_tv hHcv hHC hH₀ hn hd z hδ hδ₁
    hR hin hout
  have hVprob : IsProbabilityMeasure (gibbs V) := gibbs_probability hHV.1
  have hWprob : IsProbabilityMeasure (gibbs W) := gibbs_probability hVW.1
  let t := δ/R^2
  have ht : 0 < t := div_pos hδ (sq_pos_of_pos hR)
  have hstr : StrongConvexOn Set.univ t V := by
    rw [strongConvexOn_iff_convex, show (fun x => V x-t/2*‖x‖^2) = H from by
      funext x; dsimp only [V,t]; ring]
    exact hHcv
  have hV := strongConvexOn_zero.mp (hstr.mono ht.le)
  have hVD : Differentiable ℝ V := by
    have hqD : Differentiable ℝ (fun x : E => δ/R^2*‖x‖^2*(2:ℝ)⁻¹) :=
      (((differentiable_id : Differentiable ℝ (id : E → E)).norm_sq ℝ).const_mul (δ/R^2)).mul_const _
    convert hD.add hqD using 1
    funext x
    simp only [V, Pi.add_apply, div_eq_mul_inv]
  have hVn (x : E) : 0 ≤ V x :=
    add_nonneg (hn x) (div_nonneg (mul_nonneg ht.le (sq_nonneg _)) (by norm_num))
  have hV₀ : V 0 = 0 := by simp [V, hH₀]
  have hVmode (x : E) : V 0 ≤ V x := hV₀.symm ▸ hVn x
  have hg : Measurable (gradient W) := moreau_gradient_measurable hV hVD.continuous
  have hp := lmcLaw_probability b hb h N
  have hq := lmcLaw_probability (gradient W) hg h N
  have hI := v13_lmc_implementation_tv hV hVD hVmode hh hh' hell hδ.le b hb N herr hbudget
  have sym (μ ν : Measure E) : TVTransfer.eventTV μ ν = TVTransfer.eventTV ν μ := by
    unfold TVTransfer.eventTV
    simp only [abs_sub_comm]
  apply (TVTransfer.eventTV_map_le f hf _ _).trans
  have h1 := TVTransfer.eventTV_triangle (lmcLaw b h N) (lmcLaw (gradient W) h N) (gibbs H)
  have h2 := TVTransfer.eventTV_triangle (lmcLaw (gradient W) h N) (gibbs W) (gibbs H)
  have h3 := TVTransfer.eventTV_triangle (gibbs W) (gibbs V) (gibbs H)
  rw [sym (lmcLaw b h N) (lmcLaw (gradient W) h N)] at h1
  rw [sym (gibbs W) (gibbs V), sym (gibbs V) (gibbs H)] at h3
  linarith only [h1,h2,h3,hI,hmix,hHV.2,hVW.2.2.2]

/-- The manuscript's radius, step size, iteration count and residual
power, composed with the actual stopped gradient-only search and the
true Markov-chain readout. Exact LMC mixing is a visible premise,
rather than an unformalized invocation of a comparison theorem. -/
theorem v13_scheduled_search_readout {F : Type*} [MeasurableSpace F] (f : E → F) (hf : Measurable f)
    {H : E → ℝ} {m : ℝ} (hH : StrongConvexOn Set.univ m H) (hm : 0 < m)
    (hD : Differentiable ℝ H) (hH₀ : H 0 = 0) (hn : ∀ x, 0 ≤ H x)
    (hd : 1 ≤ Module.finrank ℝ E) (z : E)
    {δ C' cstep u K L : ℝ} {L₀ : ℝ≥0}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/6) (hcC : 0 ≤ C') (hc : 0 < cstep) (hc' : cstep ≤ 1)
    (hu : 2 ≤ u) (hdu : (Module.finrank ℝ E : ℝ) ≤ u) (hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hL : 1 ≤ L) (hLL : (L₀:ℝ)+1 ≤ L)
    (c j : ℕ) (hpower : (C'*(1+102400*K^3)+1)*K ≤ (2:ℝ)^c) :
    let d : ℝ := Module.finrank ℝ E
    let R := fallbackR d δ
    let h := fallbackH cstep d δ
    let N := fallbackN C' d δ h u
    let ell := (u^(c+11))⁻¹
    let V : E → ℝ := fun x => H x + (δ/R^2)*‖x‖^2/2
    let W := fun y => (moreauEnvelope 1 (fun x => (V x : EReal)) y).toReal
    let _ := FiniteDimensional.complete ℝ E
    (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) →
    (∀ x, H x ≤ d → ‖x‖ ≤ R) →
    LipschitzWith L₀ (gradient V) →
    2*L^2/ell ≤ (2:ℝ)^j →
    TVTransfer.eventTV (lmcLaw (gradient W) h N) (gibbs W) ≤ δ →
    TVTransfer.eventTV ((lmcLaw (proximalSearchDrift V ell j) h N).map f) ((gibbs H).map f) ≤ (45/2)*δ := by
  intro d R h N ell V W _ hin hout hLip hj hmix
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd₁ : 1 ≤ d := by dsimp only [d]; exact_mod_cast hd
  have hd₀ : 0 < d := zero_lt_one.trans_le hd₁
  have hR : 0 < R := by dsimp only [R, fallbackR]; positivity
  have ⟨hh,hh'⟩ := fallback_stepSize hc hc' hd₁ hδ (hδ₁.trans (by norm_num))
  have hu' : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 2).trans hu
  have ⟨hB,hT⟩ := fallbackTime_bound hcC hd₀.le hdu hδ hh hh' hu' hK.le hδu
  let B := C'*(1+102400*K^3)+1
  have ⟨hell,hell',hscale⟩ := fallbackTolerance hu (zero_le_one.trans hB) hK hδ hδu c hpower
  have hbudget : (h*(N:ℝ)*ell^2/4)*(1+d*(1+2*h*N)) ≤ δ^2 :=
    fallback_schedule_budget hh.le hell.le hδ.le (B:=B) hB hu' hd₀.le hdu hT hscale
  have hb := proximalSearchDrift_measurable hLip.continuous.measurable ell j
  refine v13_lmc_rounded_readout f hf hH hm hD hH₀ hn hd z hδ hδ₁ hR hin hout hh hh' hell.le
    (proximalSearchDrift V ell j) hb N hbudget ?_ hmix
  let t := δ/R^2
  have ht : 0 < t := div_pos hδ (sq_pos_of_pos hR)
  have hstr : StrongConvexOn Set.univ t V := by
    rw [strongConvexOn_iff_convex, show (fun x => V x-t/2*‖x‖^2) = H from by
      funext x; dsimp only [V,t]; ring]
    exact strongConvexOn_zero.mp (hH.mono hm.le)
  have hV := strongConvexOn_zero.mp (hstr.mono ht.le)
  have hVD : Differentiable ℝ V := by
    have hqD : Differentiable ℝ (fun x : E => δ/R^2*‖x‖^2*(2:ℝ)⁻¹) :=
      (((differentiable_id : Differentiable ℝ (id : E → E)).norm_sq ℝ).const_mul (δ/R^2)).mul_const _
    convert hD.add hqD using 1
    funext x
    simp only [V, Pi.add_apply, div_eq_mul_inv]
  have hVn (x : E) : 0 ≤ V x :=
    add_nonneg (hn x) (div_nonneg (mul_nonneg ht.le (sq_nonneg _)) (by norm_num))
  have hV₀ : V 0 = 0 := by simp [V, hH₀]
  have hVmode (x : E) : V 0 ≤ V x := hV₀.symm ▸ hVn x
  exact proximalSearchDrift_error hV hVD hVmode hL hLL (lipschitzWith_iff_norm_sub_le.mp hLip)
    hd hell hell' j hj


end Rounded


end LMC

end
end ColdStartV13.ApproxLMCTransfer
