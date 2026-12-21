import ColdStartV13.PosteriorMeanEntropy
import ColdStartV13.GibbsTransportAllLaws
import Mathlib.Probability.Distributions.Gaussian.Fernique
import ColdStartV13.ConditionalFibres
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Conditional momentum mean controlled by excess phase entropy

The reference momentum is the actual standard Gaussian. The fibrewise
Gibbs variational lower bound is integrated in the position coordinate,
and the KL chain rule identifies its exact conditional entropy budget.
-/

namespace ColdStartV13.KineticMomentumEntropy
open MeasureTheory ProbabilityTheory InformationTheory ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem stdGaussian_linear (u : E) :
    Integrable (fun p : E => Real.exp (inner ℝ u p)) (stdGaussian E) ∧
      Real.log (∫ p, Real.exp (inner ℝ u p) ∂(stdGaussian E)) = ‖u‖^2/2 := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have hM : Measurable L := L.continuous.measurable
  have hmean : (∫ p, L p ∂(stdGaussian E)) = 0 := by
    change (∫ p, inner ℝ u p ∂(stdGaussian E)) = 0
    have h := integral_inner (𝕜:=ℝ) (μ:=stdGaussian E) IsGaussian.integrable_id u
    rw [show (∫ p, inner ℝ u p ∂(stdGaussian E)) = inner ℝ u (∫ p, p ∂(stdGaussian E)) by exact h,
      integral_id_stdGaussian,inner_zero_right]
  have hmap : (stdGaussian E).map L = gaussianReal 0 (‖u‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, hmean, variance_dual_stdGaussian, innerSL_apply_norm]
  change Integrable (fun p : E => Real.exp (L p)) _ ∧ _
  constructor
  · change Integrable ((fun x : ℝ => Real.exp x) ∘ L) _
    rw [← integrable_map_measure (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp x) ((stdGaussian E).map L)) hM.aemeasurable, hmap]
    simpa using (integrable_exp_mul_gaussianReal (μ:=0) (v:=(‖u‖^2).toNNReal) 1)
  · change Real.log (∫ p, Real.exp (L p) ∂(stdGaussian E)) = _
    rw [← integral_map hM.aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp x) ((stdGaussian E).map L)), hmap]
    have hmgf := congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=(‖u‖^2).toNNReal)) 1
    simp only [mgf, one_mul, one_pow, mul_one, zero_add, Real.coe_toNNReal _ (sq_nonneg _)] at hmgf
    rw [hmgf, Real.log_exp]

/-- Pointwise conditional-mean entropy cost versus actual Gaussian momentum. -/
theorem gaussian_mean_cost (P : Measure E) [IsProbabilityMeasure P] (hi : Integrable id P) :
    ENNReal.ofReal (‖(∫ p, p ∂P)‖^2/2) ≤ klDiv P (stdGaussian E) := by
  have h := PosteriorMeanEntropy.mean_shift_of_log_mgf (P:=P) (R:=stdGaussian E)
    one_pos hi (fun u => (stdGaussian_linear u).1) (fun u => by
      rw [(stdGaussian_linear u).2, integral_id_stdGaussian, inner_zero_right, zero_add, mul_one])
  rw [← mul_one_div, ← mul_comm (1/2)]
  simpa only [integral_id_stdGaussian, sub_zero] using h

variable {A : Type*} [MeasurableSpace A]

/-- The excess phase KL dominates half the actual position-conditional
momentum mean squared norm, including phases with infinite entropy. -/
theorem joint_conditional_mean_cost (μ η : Measure A) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] (κ : Kernel A E) [IsMarkovKernel κ]
    (hi : Integrable (Prod.snd : A×E→E) (μ ⊗ₘ κ)) :
    klDiv μ η +
      (∫⁻ a, ENNReal.ofReal (‖(∫ p, p ∂(κ a))‖^2/2) ∂μ) ≤
      klDiv (μ ⊗ₘ κ) (η.prod (stdGaussian E)) := by
  rw [← Measure.compProd_const, klDiv_compProd_eq_add_lintegral]
  apply add_le_add_right
  apply lintegral_mono_ae
  filter_upwards [(Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1] with a ha
  exact gaussian_mean_cost (κ a) ha

/-- A disintegration represents the genuine conditional expectation of
the momentum under the joint phase law, not only an abstract mean. -/
theorem conditional_mean_eq_condExp (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A E) [IsMarkovKernel κ]
    (hi : Integrable (Prod.snd : A×E→E) (μ ⊗ₘ κ)) :
    (fun z : A×E => ∫ p, p ∂(κ z.1)) =ᵐ[μ ⊗ₘ κ]
      (μ ⊗ₘ κ)[(Prod.snd : A×E→E) | (inferInstance : MeasurableSpace A).comap Prod.fst] := by
  let g : A×Unit→E := fun z => ∫ p, p ∂(κ z.1)
  have hg0 : StronglyMeasurable (fun a : A => ∫ p, p ∂(κ a)) :=
    (continuous_id.stronglyMeasurable : StronglyMeasurable (id : E→E)).integral_kernel
  have hg : StronglyMeasurable g := hg0.comp_measurable measurable_fst
  have hf := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi |>.1
  have h := ConditionalFibres.conditional_of_fibres μ κ
    (Y := fun _ : E => ()) measurable_const hi hg (by
      filter_upwards [hf] with a ha
      have hM : (inferInstance : MeasurableSpace Unit).comap (fun _ : E => ()) = ⊥ := by
        exact MeasurableSpace.comap_const ()
      rw [hM,condExp_bot])
  have he : (inferInstance : MeasurableSpace (A×Unit)).comap (fun z : A×E => (z.1,())) =
      (inferInstance : MeasurableSpace A).comap (Prod.fst : A×E→A) := by
    apply le_antisymm
    · rw [show (fun z : A×E => (z.1,())) = (fun x : A => (x,())) ∘ Prod.fst by rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.prodMk measurable_const).comap_le
    · rw [show (Prod.fst : A×E→A) = Prod.fst ∘ (fun z : A×E => (z.1,())) by rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  dsimp only at h
  rw [he] at h
  exact h


/-- With finite joint phase divergence the actual momentum is automatically
in L², and the Gaussian conditional mean has the exact cost \(2K\). -/
theorem momentum_condExp_energy_le (Λ : Measure (A×E)) [IsProbabilityMeasure Λ]
    (η : Measure A) [IsProbabilityMeasure η]
    (hFin : klDiv Λ (η.prod (stdGaussian E)) ≠ ⊤) :
    MemLp (Prod.snd : A×E→E) 2 Λ ∧
    Integrable (fun z => ‖Λ[(Prod.snd : A×E→E) |
      (inferInstance : MeasurableSpace A).comap Prod.fst] z‖^2) Λ ∧
    (∫ z, ‖Λ[(Prod.snd : A×E→E) |
      (inferInstance : MeasurableSpace A).comap Prod.fst] z‖^2 ∂Λ) ≤
      2*((klDiv Λ (η.prod (stdGaussian E))).toReal - (klDiv Λ.fst η).toReal) := by
  let γ := stdGaussian E
  have hFinS : klDiv Λ.snd γ ≠ ⊤ := by
    have h := klDiv_map_le Λ (η.prod γ) measurable_snd
    rw [← Measure.snd, ← Measure.snd, Measure.snd_prod] at h
    exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr hFin))
  have hFinX : klDiv Λ.fst η ≠ ⊤ := by
    have h := klDiv_map_le Λ (η.prod γ) measurable_fst
    rw [← Measure.fst, ← Measure.fst, Measure.fst_prod] at h
    exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr hFin))
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq γ
  have hp := GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment
    Λ.snd γ hFinS ha (0:E) (by simpa only [sub_zero] using hi)
  have hp' : MemLp (Prod.snd : A×E→E) 2 Λ :=
    hp.comp_of_map measurable_snd.aemeasurable
  have h1 : Integrable (Prod.snd : A×E→E) Λ := hp'.integrable (by norm_num)
  refine ⟨hp',?_⟩
  let κ := Λ.condKernel
  have hD : Λ.fst ⊗ₘ κ = Λ := Λ.disintegrate κ
  have h1' : Integrable (Prod.snd : A×E→E) (Λ.fst ⊗ₘ κ) := hD.symm ▸ h1
  have hm := joint_conditional_mean_cost Λ.fst η κ h1'
  rw [hD] at hm
  let m (a : A) : E := ∫ p, p ∂(κ a)
  let f (a : A) : ℝ := ‖m a‖^2/2
  have hfM : StronglyMeasurable f := by
    have hmM : StronglyMeasurable m :=
      (continuous_id.stronglyMeasurable : StronglyMeasurable (id : E→E)).integral_kernel
    exact (hmM.norm.pow 2).div stronglyMeasurable_const
  have hfN : ∀ a, 0 ≤ f a := by intro a; dsimp [f]; positivity
  let C := ∫⁻ a, ENNReal.ofReal (f a) ∂Λ.fst
  change klDiv Λ.fst η + C ≤ _ at hm
  have hC : C ≠ ⊤ := ne_of_lt (((le_add_self : C ≤ _ + C).trans hm).trans_lt
    (lt_top_iff_ne_top.mpr hFin))
  have hfI : Integrable f Λ.fst := (lintegral_ofReal_ne_top_iff_integrable
    hfM.aestronglyMeasurable (Filter.Eventually.of_forall hfN)).mp hC
  have hLR := ENNReal.toReal_mono hFin hm
  rw [ENNReal.toReal_add hFinX hC, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hfN) hfM.aestronglyMeasurable] at hLR
  have hfComp : Integrable (f ∘ Prod.fst) Λ := hfI.comp_aemeasurable measurable_fst.aemeasurable
  have hExp := conditional_mean_eq_condExp Λ.fst κ h1'
  rw [hD] at hExp
  change (m ∘ Prod.fst) =ᵐ[Λ] _ at hExp
  have hSq : (fun z : A×E => 2*(f ∘ Prod.fst) z) =ᵐ[Λ]
      fun z => ‖Λ[(Prod.snd : A×E→E) | (inferInstance : MeasurableSpace A).comap Prod.fst] z‖^2 :=
    hExp.mono (fun z hz => by simp only [f, Function.comp_apply] at *; rw [← hz]; ring)
  refine ⟨(hfComp.const_mul 2).congr hSq, ?_⟩
  rw [← integral_congr_ae hSq, integral_const_mul]
  have hMap : (∫ z, (f ∘ Prod.fst) z ∂Λ) = ∫ a, f a ∂Λ.fst :=
    (integral_map measurable_fst.aemeasurable hfM.aestronglyMeasurable).symm
  rw [hMap]
  linarith only [hLR]

end
end ColdStartV13.KineticMomentumEntropy

#print axioms ColdStartV13.KineticMomentumEntropy.gaussian_mean_cost
#print axioms ColdStartV13.KineticMomentumEntropy.joint_conditional_mean_cost
#print axioms ColdStartV13.KineticMomentumEntropy.conditional_mean_eq_condExp
#print axioms ColdStartV13.KineticMomentumEntropy.momentum_condExp_energy_le
