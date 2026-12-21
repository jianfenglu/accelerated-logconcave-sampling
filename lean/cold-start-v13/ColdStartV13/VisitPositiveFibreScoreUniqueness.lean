import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace ColdStartV13.VisitPositiveFibreScoreUniqueness
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 750000

/-- Under a genuine composition-product, the smooth likelihood in a fibre is
the canonical conditional likelihood up to a positive retained-only constant.
No measurability or differentiability of that constant in the retained row is needed. -/
theorem proportional {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : Measure E) [IsProbabilityMeasure γ] [γ.IsOpenPosMeasure]
    (K : Kernel A E) [IsMarkovKernel K] (f g : A×E→ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ a, Continuous (fun y=>f (a,y))) (hg' : ∀ a, Continuous (fun y=>g (a,y)))
    (hfpos : ∀ z,0<f z) (hgpos : ∀ z,0<g z)
    (hK : ∀ a,K a=γ.withDensity (fun y=>ENNReal.ofReal (g (a,y))))
    (h : ν ⊗ₘ K = (μ.prod γ).withDensity (ENNReal.ofReal ∘ f)) :
    ∀ᵐ a ∂ν, ∃ b : ℝ, 0<b ∧ ∀ y,f (a,y)=b*g (a,y) := by
  have hν : ν ≪ μ := by
    have habs : (ν ⊗ₘ K) ≪ μ.prod γ := by rw [h]; exact withDensity_absolutelyContinuous _ _
    have he := habs.map measurable_fst
    rw [←Measure.fst,←Measure.fst,Measure.fst_compProd,Measure.fst_prod] at he
    exact he
  let c := ν.rnDeriv μ
  let D := Kernel.const A γ
  let g' := fun a y=>ENNReal.ofReal (g (a,y))
  have hc : Measurable c := Measure.measurable_rnDeriv _ _
  have hg'' : Measurable (Function.uncurry g') := ENNReal.measurable_ofReal.comp hg
  have hD : D.withDensity g'=K := by
    ext a s hs
    rw [Kernel.withDensity_apply D hg'',Kernel.const_apply,hK]
  let : IsSFiniteKernel (D.withDensity g') := hD.symm ▸ (inferInstance : IsSFiniteKernel K)
  have hJ : (μ.prod γ).withDensity (fun z=>c z.1*g' z.1 z.2) = ν ⊗ₘ K := by
    have h' := Measure.withDensity_compProd_withDensity (μ:=μ) (κ:=D) hc hg''
    rw [Measure.compProd_const,Measure.withDensity_rnDeriv_eq ν μ hν,hD] at h'
    exact h'.symm
  have hG : Measurable (fun z : A×E=>c z.1*g' z.1 z.2) := (hc.comp measurable_fst).mul hg''
  have hEq := (withDensity_eq_iff_of_sigmaFinite (μ:=μ.prod γ)
    hG.aemeasurable (ENNReal.measurable_ofReal.comp hf).aemeasurable).mp (hJ.trans h)
  have hE := hν.ae_le (Measure.ae_ae_eq_curry_of_prod hEq)
  filter_upwards [hE] with a ha
  let b := (c a).toReal
  have hh : (fun y=>f (a,y)) = fun y=>b*g (a,y) := by
    apply Measure.eq_of_ae_eq (μ:=γ) _ (hf' a) (continuous_const.mul (hg' a))
    filter_upwards [ha] with y hy
    have hR := congrArg ENNReal.toReal hy
    change (c a*ENNReal.ofReal (g (a,y))).toReal=(ENNReal.ofReal (f (a,y))).toReal at hR
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hgpos (a,y)).le,ENNReal.toReal_ofReal (hfpos (a,y)).le] at hR
    exact hR.symm
  have hPos : 0<b := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    have i := hfpos (a,y)
    rw [congrFun hh y] at i
    exact pos_of_mul_pos_left i (hgpos (a,y)).le
  exact ⟨b,hPos,congrFun hh⟩

theorem log_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E→ℝ) (hg : ∀y,0<g y) {b : ℝ} (hb : 0<b) (h : ∀y,f y=b*g y)
    (y : E) (hd : DifferentiableAt ℝ (Real.log ∘ g) y) :
    fderiv ℝ (Real.log ∘ f) y=fderiv ℝ (Real.log ∘ g) y := by
  rw [show Real.log ∘ f=(fun x=>Real.log (g x)+Real.log b) by
    funext x
    exact (congrArg Real.log (h x)).trans ((Real.log_mul hb.ne' (hg x).ne').trans (add_comm _ _))]
  exact (hd.hasFDerivAt.add_const (Real.log b)).fderiv
end
end ColdStartV13.VisitPositiveFibreScoreUniqueness
#print axioms ColdStartV13.VisitPositiveFibreScoreUniqueness.proportional
#print axioms ColdStartV13.VisitPositiveFibreScoreUniqueness.log_derivative
