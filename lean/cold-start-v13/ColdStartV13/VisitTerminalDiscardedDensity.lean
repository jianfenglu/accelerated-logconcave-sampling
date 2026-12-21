import Mathlib.Probability.Kernel.Composition.WithDensity
import ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.VisitTerminalDiscardedDensity
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual discarded-coordinate conditional law of a positive
integrable native Haar density, without a Gaussian actual input or
a conditional entropy premise. Its normalizer depends only on the
retained physical variables. -/
theorem actual (ρ : Measure A) [SFinite ρ]
    (P : Measure (A×E)) [IsProbabilityMeasure P]
    (f : A×E→ℝ) (hf : Measurable f)
    (hC : ∀ a, Continuous (fun n=>f (a,n))) (hpos : ∀ z,0<f z)
    (hInt : ∀ a,Integrable (fun n=>f (a,n)) volume)
    (hP : P=densityLaw (ρ.prod (volume : Measure E)) f) :
    let Z := fun a=>∫ n,f (a,n) ∂(volume : Measure E)
    let κ := (Kernel.const A (volume : Measure E)).withDensity
      (fun a n=>ENNReal.ofReal (f (a,n)/Z a))
    IsMarkovKernel κ ∧ P=P.fst ⊗ₘ κ ∧
      (∀ a,0<Z a) ∧
      ∀ a,κ a=densityLaw volume (fun n=>f (a,n)/Z a) := by
  intro Z κ

  let v : Measure E := volume
  have hZ (a : A) : 0<Z a :=
    integral_pos_of_integrable_nonneg_nonzero (x:=(0:E)) (hC a) (hInt a)
      (fun n=>(hpos _).le) (hpos _).ne'
  have hZm : Measurable Z := hf.stronglyMeasurable.integral_prod_right'.measurable
  let ψ := fun a n=>ENNReal.ofReal (f (a,n)/Z a)
  have hm : Measurable (Function.uncurry ψ) :=
    (hf.div (hZm.comp measurable_fst)).ennreal_ofReal
  have hκ (a : A) : κ a=densityLaw v (fun n=>f (a,n)/Z a) := by
    dsimp only [κ]
    rw [Kernel.withDensity_apply _ hm,Kernel.const_apply]
    rfl
  have hmass (a : A) : (∫⁻ n,ENNReal.ofReal (f (a,n)) ∂v)=ENNReal.ofReal (Z a) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt a) (ae_of_all _ fun n=>(hpos (a,n)).le)).symm
  let hMark : IsMarkovKernel κ := ⟨fun a=>⟨by
    rw [hκ a]
    unfold densityLaw
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have hF (n : E) : ENNReal.ofReal (f (a,n)/Z a) =
        (ENNReal.ofReal (Z a))⁻¹*ENNReal.ofReal (f (a,n)) := by
      rw [←ENNReal.ofReal_inv_of_pos (hZ a),←ENNReal.ofReal_mul (inv_nonneg.mpr (hZ a).le),
        div_eq_mul_inv,mul_comm]
    simp_rw [hF]
    have hslice : Measurable (fun n : E=>ENNReal.ofReal (f (a,n))) :=
      (hf.comp measurable_prodMk_left).ennreal_ofReal
    rw [lintegral_const_mul _ hslice,hmass]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hZ a)).ne' ENNReal.ofReal_ne_top
    ⟩⟩
  let : IsMarkovKernel κ := hMark
  let P₀ := ρ.withDensity (fun a=>ENNReal.ofReal (Z a))
  have hJoin : P₀ ⊗ₘ κ=densityLaw (ρ.prod v) f := by
    change (ρ.withDensity (fun a=>ENNReal.ofReal (Z a))) ⊗ₘ (Kernel.const A v).withDensity ψ=_
    have hh := Measure.withDensity_compProd_withDensity (μ:=ρ) (κ:=Kernel.const A v) hZm.ennreal_ofReal hm
    rw [Measure.compProd_const] at hh
    rw [hh]
    apply withDensity_congr_ae
    exact ae_of_all _ fun z=>by
      change ENNReal.ofReal (Z z.1)*ENNReal.ofReal (f z/Z z.1)=ENNReal.ofReal (f z)
      rw [←ENNReal.ofReal_mul (hZ z.1).le]
      congr 1
      field_simp [(hZ z.1).ne']
  have hLaw : P=P₀ ⊗ₘ κ := hP.trans hJoin.symm
  have hMarg : P.fst=P₀ := by rw [hLaw,Measure.fst_compProd]
  exact ⟨hMark,by rw [hMarg];exact hLaw,hZ,hκ⟩

end
end ColdStartV13.VisitTerminalDiscardedDensity
#print axioms ColdStartV13.VisitTerminalDiscardedDensity.actual
