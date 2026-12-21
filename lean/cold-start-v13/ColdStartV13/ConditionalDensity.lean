import ColdStartV13.ConditionalQuantileLift

/-! # Actual product-law decomposition into a prefix and a scalar fiber -/
namespace ColdStartV13.ConditionalDensity

open MeasureTheory ProbabilityTheory Function Set Filter
open ColdStartV13.ConditionalQuantileLift ColdStartV13.ParametricQuantile
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {H : Type*} [MeasurableSpace H]

def prefixMass (p : H × ℝ → ℝ) (x : H) : ℝ := ∫ y, p (x,y) ∂volume

def conditionalDensity (p : H × ℝ → ℝ) (x : H) (y : ℝ) : ℝ :=
  p (x,y)/prefixMass p x

theorem prefixMass_measurable {p : H × ℝ → ℝ} (hp : Measurable p) :
    Measurable (prefixMass p) :=
  hp.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace H] in
theorem prefixMass_pos {p : H × ℝ → ℝ} (hc : ∀ x, Continuous (fun y => p (x,y)))
    (hi : ∀ x, Integrable (fun y => p (x,y)) volume)
    (hpos : ∀ xy, 0 < p xy) (x : H) :
    0 < prefixMass p x :=
  integral_pos_of_integrable_nonneg_nonzero (x:=0) (hc x) (hi x)
    (fun y => (hpos (x,y)).le) (hpos (x,0)).ne'

omit [MeasurableSpace H] in
theorem conditionalDensity_fiber {p : H × ℝ → ℝ}
    (hc : ∀ x, Continuous (fun y => p (x,y)))
    (hi : ∀ x, Integrable (fun y => p (x,y)) volume)
    (hpos : ∀ xy, 0 < p xy) : PositiveFiber (conditionalDensity p) := by
  refine ⟨fun x => (hi x).div_const _,fun x => (hc x).div_const _,
    fun x y => div_pos (hpos (x,y)) (prefixMass_pos hc hi hpos x),?_⟩
  intro x
  unfold conditionalDensity
  rw [integral_div]
  exact div_self (prefixMass_pos hc hi hpos x).ne'

theorem conditionalDensity_measurable {p : H × ℝ → ℝ} (hp : Measurable p) :
    Measurable (uncurry (conditionalDensity p)) := by
  exact hp.div ((prefixMass_measurable hp).comp measurable_fst)

/-- Exact Haar product conditional decomposition, not merely a
compatibility assumption on the fiber laws. -/
theorem product_density_eq_compProd (σ : Measure H) [SFinite σ] {p : H × ℝ → ℝ} (hp : Measurable p)
    (hc : ∀ x, Continuous (fun y => p (x,y)))
    (hi : ∀ x, Integrable (fun y => p (x,y)) volume)
    (hpos : ∀ xy, 0 < p xy) :
    ((σ.prod (volume : Measure ℝ)).withDensity
      (fun x => ENNReal.ofReal (p x))) =
      (σ.withDensity (fun x => ENNReal.ofReal (prefixMass p x))) ⊗ₘ
        densityKernel (conditionalDensity p) := by
  have hm : Measurable (fun x => ENNReal.ofReal (prefixMass p x)) :=
    ENNReal.measurable_ofReal.comp (prefixMass_measurable hp)
  have hf : Measurable (uncurry (fun x y => ENNReal.ofReal (conditionalDensity p x y))) :=
    ENNReal.measurable_ofReal.comp (conditionalDensity_measurable hp)
  let : IsMarkovKernel ((Kernel.const H (volume : Measure ℝ)).withDensity
      (fun x y => ENNReal.ofReal (conditionalDensity p x y))) :=
    densityKernel_markov (conditionalDensity_measurable hp) (conditionalDensity_fiber hc hi hpos)
  have h := Measure.withDensity_compProd_withDensity
    (μ:=σ) (κ:=Kernel.const H (volume : Measure ℝ)) hm hf
  rw [Measure.compProd_const] at h
  change _ = (σ.withDensity (fun x => ENNReal.ofReal (prefixMass p x))) ⊗ₘ
    ((Kernel.const H volume).withDensity (fun x y => ENNReal.ofReal (conditionalDensity p x y)))
  rw [h]
  congr 1
  funext x
  change ENNReal.ofReal (p x) =
    ENNReal.ofReal (prefixMass p x.1)*ENNReal.ofReal (p x/prefixMass p x.1)
  have hM := prefixMass_pos hc hi hpos x.1
  rw [← ENNReal.ofReal_mul hM.le]
  congr 1
  field_simp [hM.ne']

end
end ColdStartV13.ConditionalDensity
