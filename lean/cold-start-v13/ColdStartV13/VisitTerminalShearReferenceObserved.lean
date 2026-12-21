import ColdStartV13.VisitTerminalShearReferenceLaw
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MapComap

namespace ColdStartV13.VisitTerminalShearReferenceObserved
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalShearReferenceLaw
open scoped ENNReal
noncomputable section

section Product
variable {A B O : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace O]

/-- Keep the original observed momentum next to the retained
position, moving only the order of the discarded coordinate. -/
def read (z : (A×B)×O) : (A×O)×B := ((z.1.1,z.2),z.1.2)

theorem read_measurable : Measurable (read (A:=A) (B:=B) (O:=O)) :=
  ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)

/-- The independent O₀ coordinate of the reference does not change
the discarded Gibbs fibre given retained (x,O₀). -/
theorem attach (ν : Measure A) [IsFiniteMeasure ν] (κ : Kernel A B) [IsMarkovKernel κ]
    (γ : Measure O) [IsProbabilityMeasure γ] :
    ((ν ⊗ₘ κ).prod γ).map read =
      (ν.prod γ) ⊗ₘ (κ.comap (Prod.fst : A×O→A) measurable_fst) := by
  ext1 U hU
  rw [←lintegral_indicator_one hU,←lintegral_indicator_one hU]
  let f : (A×O)×B→ℝ≥0∞ := U.indicator 1
  have hf : Measurable f := measurable_const.indicator hU
  change (∫⁻ z,f z ∂((ν ⊗ₘ κ).prod γ).map read) =
    ∫⁻ z,f z ∂(ν.prod γ) ⊗ₘ (κ.comap (Prod.fst : A×O→A) measurable_fst)
  rw [lintegral_map hf read_measurable,Measure.lintegral_compProd hf]
  let g : (A×B)×O→ℝ≥0∞ := f ∘ read
  have hg : Measurable g := hf.comp read_measurable
  let G : A×B→ℝ≥0∞ := fun z=>∫⁻ o,g (z,o) ∂γ
  have hG : Measurable G := hg.lintegral_prod_right'
  have hR : Measurable (fun z : A×O=>∫⁻ n,f (z,n) ∂κ z.1) := by
    let K : Kernel (A×O) B := κ.comap (Prod.fst : A×O→A) measurable_fst
    exact hf.lintegral_kernel_prod_right' (κ := K)
  change (∫⁻ z,g z ∂(ν ⊗ₘ κ).prod γ)=∫⁻ z, (∫⁻ n, f (z,n) ∂κ z.1) ∂ν.prod γ
  rw [lintegral_prod _ hg.aemeasurable,show (∫⁻ z,G z ∂ν ⊗ₘ κ) =
    ∫⁻ x,∫⁻ n,G (x,n) ∂κ x ∂ν from Measure.lintegral_compProd hG,lintegral_prod _ hR.aemeasurable]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun p : B×O=>f ((x,p.2),p.1)) :=
    hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact lintegral_lintegral_swap hfx.aemeasurable

end Product

section Reference
open ColdStartV13.GibbsCurvature
variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O]

/-- Actual reference for D₂ after the position shear and retention of
O₀. The discarded conditional is the literal normalized Gibbs
shear potential at x, independent of the retained momentum label. -/
theorem actual (V : E→ℝ) (hV : Continuous V) (c K : ℝ) (hK : 0≤K)
    (hi : ∀ x,Integrable (fun n=>exp (-potential V c x n)) volume)
    (γ : Measure O) [IsProbabilityMeasure γ]
    (r : Measure (E×E)) [IsFiniteMeasure r]
    (hr : r=((volume : Measure E).prod volume).withDensity
      (fun z=>ENNReal.ofReal (K*exp (-potential V c z.1 z.2)))) :
    ∃ η : Kernel (E×O) E, IsMarkovKernel η ∧
      (∀ z, η z=gibbs (potential V c z.1)) ∧
      ((r.prod γ).map read)=(r.fst.prod γ) ⊗ₘ η := by
  let W := fun x=>partition (potential V c x)
  let ρ := (volume : Measure E).withDensity (fun x=>ENNReal.ofReal (K*W x))
  let η₀ := (Kernel.const E (volume : Measure E)).withDensity
    (fun x n=>ENNReal.ofReal (exp (-potential V c x n)/W x))
  obtain ⟨hMark,hη,hd⟩ := native_disintegration V hV c K hK hi
  let : IsMarkovKernel η₀ := hMark
  have hcomp : r=ρ ⊗ₘ η₀ := hr.trans hd
  have hf : r.fst=ρ := by rw [hcomp,Measure.fst_compProd]
  let η : Kernel (E×O) E := η₀.comap (Prod.fst : E×O→E) measurable_fst
  refine ⟨η,inferInstance,fun z=>hη z.1,?_⟩
  have hh := attach r.fst η₀ γ
  rw [hf,←hcomp] at hh
  simpa only [hf,η] using hh

end Reference
end
end ColdStartV13.VisitTerminalShearReferenceObserved
#print axioms ColdStartV13.VisitTerminalShearReferenceObserved.actual
