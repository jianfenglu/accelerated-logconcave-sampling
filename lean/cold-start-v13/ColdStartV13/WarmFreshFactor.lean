import ColdStartV13.RetainedWarmLikelihood
import ColdStartV13.WarmFibreTail

/-! The genuine warmed row leaves W fresh even after conditioning
on the retained score; only the G factor is tilted. -/
namespace ColdStartV13.WarmFreshFactor
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.WarmClockFibre ColdStartV13.LocalZeroGainRN
open ColdStartV13.RetainedWarmLikelihood
open scoped InnerProduct
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def momentumFibre (ell : E→ℝ) (y : E) (c : ℝ) : Measure E :=
  (stdGaussian E).tilted (fun g => ell (y+c • g))

theorem warm_fresh_product (ell : E→ℝ) (hℓ : Measurable ell) (y : E) (c : ℝ) :
    warm ell y c = (stdGaussian E).prod (momentumFibre ell y c) := by
  let Γ := stdGaussian E
  let f : E→ℝ := fun g => ell (y+c • g)
  have hMeas : Measurable f := by
    change Measurable (ell ∘ fun g : E => y+c • g)
    exact hℓ.comp (by fun_prop)
  have hZ : (∫ a : E×E, Real.exp (f a.2) ∂Γ.prod Γ) = ∫ g : E, Real.exp (f g) ∂Γ := by
    rw [← integral_map measurable_snd.aemeasurable hMeas.exp.aestronglyMeasurable,Measure.map_snd_prod]
    simp
  have hN : Measurable (fun g => ENNReal.ofReal (Real.exp (f g)/(∫ a,Real.exp (f a) ∂Γ))) :=
    (hMeas.exp.div_const _).ennreal_ofReal
  change (Γ.prod Γ).tilted (f ∘ Prod.snd) = Γ.prod (Γ.tilted f)
  unfold Measure.tilted
  change (Γ.prod Γ).withDensity (fun g => ENNReal.ofReal (Real.exp (f g.2)/(∫ a : E×E,Real.exp (f a.2) ∂Γ.prod Γ))) =
    Γ.prod (Γ.withDensity fun g => ENNReal.ofReal (Real.exp (f g)/(∫ a,Real.exp (f a) ∂Γ)))
  rw [hZ,prod_withDensity_right hN]

theorem actual_warm_fresh_product (μ : Measure E) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (y : E) (c : ℝ) :
    warm (ell μ β) y c = (stdGaussian E).prod (momentumFibre (ell μ β) y c) :=
  warm_fresh_product _ (ell_contDiff μ hβ).continuous.measurable y c

theorem warm_fresh_pairing (ell : E→ℝ) (hℓ : Measurable ell) (y : E) (c : ℝ)
    (f z : E→E) (hf : Integrable f (stdGaussian E)) (hz : Integrable z (momentumFibre ell y c))
    [SFinite (momentumFibre ell y c)] :
    (∫ a : E×E, inner ℝ (f a.1) (z a.2) ∂warm ell y c) =
      inner ℝ (∫ w, f w ∂stdGaussian E) (∫ g, z g ∂momentumFibre ell y c) := by
  let Γ := stdGaussian E
  let ν := momentumFibre ell y c
  rw [warm_fresh_product ell hℓ y c]
  have hm : AEStronglyMeasurable (fun a : E×E => inner ℝ (f a.1) (z a.2)) (Γ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst.inner hz.aestronglyMeasurable.comp_snd
  have hi : Integrable (fun a : E×E => inner ℝ (f a.1) (z a.2)) (Γ.prod ν) :=
    (hf.norm.mul_prod hz.norm).mono' hm (Filter.Eventually.of_forall fun a => abs_real_inner_le_norm _ _)
  rw [integral_prod _ hi]
  have he (w : E) : (∫ g, inner ℝ (f w) (z g) ∂ν) =
      inner ℝ (f w) (∫ g, z g ∂ν) := (innerSL ℝ (f w)).integral_comp_comm hz
  let Z := ∫ g, z g ∂ν
  have hOuter : (fun w => ∫ g, inner ℝ (f w) (z g) ∂ν) = fun w => innerSL ℝ Z (f w) := by
    funext w
    exact (he w).trans (real_inner_comm _ _)
  rw [hOuter,(innerSL ℝ Z).integral_comp_comm hf]
  exact real_inner_comm _ _

end
end ColdStartV13.WarmFreshFactor
