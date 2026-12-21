import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Entropy when one endpoint of a joint law is transported

The transported endpoint need not have an inverse. Compare to a pullback
of the reference kernel based at the transported endpoint, then use KL
data processing. The price is a literal log likelihood difference.
-/
namespace ColdStartV13.KineticEndpointChange
open MeasureTheory ProbabilityTheory InformationTheory ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- Exact signed change of reference, with finite probability KL. -/
theorem klDiv_reweight {P R S : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    {f : Ω→ℝ} (hf : Measurable f) (hI : Integrable f P)
    (hS : R = S.withDensity (fun z => ENNReal.ofReal (Real.exp (f z))))
    (hFin : klDiv P R ≠ ⊤) :
    klDiv P S ≠ ⊤ ∧ (klDiv P S).toReal = (klDiv P R).toReal + ∫ z, f z ∂P := by
  have hRS : R ≪ S := by rw [hS]; exact withDensity_absolutelyContinuous _ _
  obtain ⟨hPR,hi⟩ := klDiv_ne_top_iff.mp hFin
  have hPS := hPR.trans hRS
  have hn : R.rnDeriv S =ᵐ[S] (fun z => ENNReal.ofReal (Real.exp (f z))) := by
    rw [hS]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  have hC : llr P S =ᵐ[P] fun z => llr P R z+f z := by
    filter_upwards [hPS.ae_le (Measure.rnDeriv_mul_rnDeriv (κ:=S) hPR),
      hPS.ae_le hn,Measure.rnDeriv_pos hPR,hPR.ae_le (P.rnDeriv_lt_top R)] with z hz hnr hzP hzt
    simp only [Pi.mul_apply] at hz
    rw [llr,llr,← hz,hnr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (ENNReal.toReal_pos hzP.ne' hzt.ne).ne' (Real.exp_pos _).ne',Real.log_exp]
  have hIS : Integrable (llr P S) P := (hi.add hI).congr hC.symm
  refine ⟨klDiv_ne_top hPS hIS,?_⟩
  rw [toReal_klDiv_of_measure_eq hPS (by simp),toReal_klDiv_of_measure_eq hPR (by simp),
    integral_congr_ae hC,integral_add hi hI]

/-- A first-coordinate measurable change with a compatible pushforward
on the kernel's input measure. -/
theorem map_move_compProd (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A B) [IsMarkovKernel κ] {T : A→A} (hT : Measurable T) :
    (μ ⊗ₘ κ.comap T hT).map (fun z : A×B => (T z.1,z.2)) = (μ.map T) ⊗ₘ κ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hM : Measurable (fun z : A×B => (T z.1,z.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable (fun z : A×B => f (T z.1,z.2)) := hf.comp hM
  rw [lintegral_map hf hM,Measure.lintegral_compProd hF,Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right') hT]
  simp only [Kernel.comap_apply]

/-- A normalized disintegration given by positive jointly measurable
densities has the corresponding joint density with respect to the
product of its first marginal and the common base measure. -/
private theorem joint_density (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A B)
    [IsMarkovKernel κ] (base : Measure B) [SFinite base] {d : A×B→ℝ≥0∞}
    (hd : Measurable d)
    (hκ : ∀ x, κ x = base.withDensity (fun y => d (x,y))) :
    μ ⊗ₘ κ = (μ.prod base).withDensity d := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_compProd hf,lintegral_withDensity_eq_lintegral_mul _ hd hf,
    lintegral_prod _ (hd.mul hf).aemeasurable]
  apply lintegral_congr
  intro x
  rw [hκ]
  have hd' : Measurable (fun y : B => d (x,y)) := hd.comp (measurable_const.prodMk measurable_id)
  have hf' : Measurable (fun y : B => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_withDensity_eq_lintegral_mul base hd' hf'

/-- One-sided entropy endpoint perturbation. Here d is the actual
reference conditional density, not a stipulated KL-error bound. The
likelihood difference can later be expanded for either Gaussian
conditional orientation. -/
theorem move_first_endpoint (μ η : Measure A) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] (χ κ : Kernel A B) [IsMarkovKernel χ] [IsMarkovKernel κ]
    (base : Measure B) [SFinite base] {d : A×B→ℝ}
    (hd : Measurable d) (hPos : ∀ z, 0 < d z)
    (hκ : ∀ x, κ x = base.withDensity (fun y => ENNReal.ofReal (d (x,y))))
    {T : A→A} (hT : Measurable T) (hPush : μ.map T = η)
    (hI : Integrable (fun z : A×B => Real.log (d z)-Real.log (d (T z.1,z.2))) (μ ⊗ₘ χ))
    (hFin : klDiv (μ ⊗ₘ χ) (η ⊗ₘ κ) ≠ ⊤) :
    let Q := μ ⊗ₘ χ
    let R := η ⊗ₘ κ
    let Q' := Q.map (fun z : A×B => (T z.1,z.2))
    klDiv Q' R ≠ ⊤ ∧ (klDiv Q' R).toReal ≤
      (klDiv Q R).toReal - (klDiv μ η).toReal +
        ∫ z, (Real.log (d z)-Real.log (d (T z.1,z.2))) ∂Q := by
  let Q := μ ⊗ₘ χ
  let R := η ⊗ₘ κ
  let R₀ := μ ⊗ₘ κ
  let S₀ := μ ⊗ₘ κ.comap T hT
  let U := fun z : A×B => (T z.1,z.2)
  let f := fun z : A×B => Real.log (d z)-Real.log (d (U z))
  have hU : Measurable U := (hT.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable f := hd.log.sub (hd.comp hU).log
  have hR₀ : R₀ = (μ.prod base).withDensity (fun z => ENNReal.ofReal (d z)) :=
    joint_density μ κ base hd.ennreal_ofReal hκ
  have hS₀ : S₀ = (μ.prod base).withDensity (fun z => ENNReal.ofReal (d (U z))) :=
    joint_density μ (κ.comap T hT) base (hd.comp hU).ennreal_ofReal (fun x => by
      rw [Kernel.comap_apply]; exact hκ (T x))
  have hD : R₀ = S₀.withDensity (fun z => ENNReal.ofReal (Real.exp (f z))) := by
    have hn : Measurable (fun z => ENNReal.ofReal (d (U z))) := (hd.comp hU).ennreal_ofReal
    have hf' : Measurable (fun z => ENNReal.ofReal (Real.exp (f z))) := hf.exp.ennreal_ofReal
    rw [hR₀,hS₀,← withDensity_mul _ hn hf']
    apply congrArg ((μ.prod base).withDensity)
    funext z
    rw [Pi.mul_apply,← ENNReal.ofReal_mul (hPos _).le]
    congr 1
    dsimp only [f]
    rw [Real.exp_sub, Real.exp_log (hPos z), Real.exp_log (hPos (U z))]
    field_simp [ne_of_gt (hPos (U z))]
  have hChain : klDiv Q R = klDiv μ η + klDiv Q R₀ := klDiv_compProd_eq_add _ _ _ _
  have hF : klDiv μ η ≠ ⊤ ∧ klDiv Q R₀ ≠ ⊤ :=
    ENNReal.add_ne_top.mp (hChain ▸ hFin)
  have hC := klDiv_reweight hf hI hD hF.2
  have hpush : S₀.map U = R := by
    change (μ ⊗ₘ κ.comap T hT).map U = _
    rw [map_move_compProd μ κ hT,hPush]
  have hDPI := klDiv_map_le Q S₀ hU
  rw [hpush] at hDPI
  have hR : klDiv (Q.map U) R ≠ ⊤ := ne_top_of_le_ne_top hC.1 hDPI
  refine ⟨hR,(ENNReal.toReal_mono hC.1 hDPI).trans_eq ?_⟩
  change (klDiv Q S₀).toReal = (klDiv Q R).toReal-(klDiv μ η).toReal+∫ z, f z ∂Q
  rw [hC.2,hChain,ENNReal.toReal_add hF.1 hF.2]
  ring

end
end ColdStartV13.KineticEndpointChange

#print axioms ColdStartV13.KineticEndpointChange.klDiv_reweight
#print axioms ColdStartV13.KineticEndpointChange.move_first_endpoint
