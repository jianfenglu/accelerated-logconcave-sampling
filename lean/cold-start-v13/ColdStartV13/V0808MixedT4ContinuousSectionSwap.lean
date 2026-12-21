import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.DenseEmbedding

/-! Countable probes express equality of two genuine continuous
sections as a measurable event. The conull swap is measure-polymorphic
and performs no differentiation or selection of a conditional law. -/
namespace ColdStartV13.V0808MixedT4ContinuousSectionSwap
open Set Filter MeasureTheory
noncomputable section
variable {P R X : Type*} [MeasurableSpace P] [MeasurableSpace R]
  [MeasurableSpace X] [TopologicalSpace X]

theorem sections (ρ : Measure P) [SFinite ρ] (τ : Measure R) [SFinite τ]
    (F G : (P×R)→X→ℝ) (mF : Measurable (Function.uncurry F))
    (mG : Measurable (Function.uncurry G))
    (u : ℕ→X) (hu : DenseRange u)
    (hEq : ∀ᵐ p ∂ρ,∀ᵐ r ∂τ,∀ o,F (p,r) o=G (p,r) o)
    (hCont : ∀ᵐ p ∂ρ,∀ r,Continuous (F (p,r)) ∧ Continuous (G (p,r))) :
    ∀ᵐ r ∂τ,∀ᵐ p ∂ρ,∀ o,F (p,r) o=G (p,r) o := by
  let Z := fun q : P×R=>∀ n,F q (u n)=G q (u n)
  have mZ : MeasurableSet {q | Z q} := by
    have heq : {q | Z q}=⋂ n : ℕ,{q : P×R | F q (u n)=G q (u n)} := by
      ext q
      simp [Z]
    rw [heq]
    exact MeasurableSet.iInter (fun n=>measurableSet_eq_fun
      (mF.comp (measurable_id.prodMk measurable_const))
      (mG.comp (measurable_id.prodMk measurable_const)))
  have hZ : ∀ᵐ p ∂ρ,∀ᵐ r ∂τ,Z (p,r) :=
    hEq.mono (fun _ hp=>hp.mono (fun _ hr n=>hr (u n)))
  have hSwap : ∀ᵐ r ∂τ,∀ᵐ p ∂ρ,Z (p,r) := (Measure.ae_ae_comm mZ).mp hZ
  filter_upwards [hSwap] with r hR
  filter_upwards [hR,hCont] with p hp hc
  obtain ⟨h₁,h₂⟩ := hc r
  exact fun o=>congrFun (hu.equalizer h₁ h₂ (funext hp)) o

end
end ColdStartV13.V0808MixedT4ContinuousSectionSwap
#assert_standard_axioms ColdStartV13.V0808MixedT4ContinuousSectionSwap.sections
