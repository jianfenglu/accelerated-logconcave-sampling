import ColdStartV13.StandardAxiomAudit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Bases

/-! Retained/precision Fubini for equality of *whole* continuous spatial
slices, and assembly of the nonnegative H price on the original side law.
This is independent of the spectral/conditional-tail argument. -/
namespace ColdStartV13.V0808DirectT4ClockJoin
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped MeasureTheory
noncomputable section

/-- Countably many spatial tests make the event measurable. Continuity
recovers the whole spatial function after the measured Fubini swap. -/
theorem swap_whole_spatial {P A S : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [TopologicalSpace S] [SeparableSpace S] [Nonempty S]
    (ρ : Measure P) [SFinite ρ] (τ : Measure A) [SFinite τ]
    (F G : P→A→S→ℝ) (legal : Set P) (hLegal : ∀ᵐ p ∂ρ,p∈legal)
    (hFm : ∀ z,Measurable (fun q : P×A=>F q.1 q.2 z))
    (hGm : ∀ z,Measurable (fun q : P×A=>G q.1 q.2 z))
    (hFC : ∀ p∈legal,∀ a,Continuous (F p a))
    (hGC : ∀ p∈legal,∀ a,Continuous (G p a))
    (h : ∀ᵐ p ∂ρ,∀ᵐ a ∂τ,F p a=G p a) :
    ∀ᵐ a ∂τ,∀ᵐ p ∂ρ,F p a=G p a := by
  let u := denseSeq S
  have hd : DenseRange u := denseRange_denseSeq S
  let C : P→A→Prop := fun p a=>∀ n : ℕ,F p a (u n)=G p a (u n)
  have hC : MeasurableSet {q : P×A | C q.1 q.2} := by
    change MeasurableSet {q : P×A | ∀ n,F q.1 q.2 (u n)=G q.1 q.2 (u n)}
    rw [show {q : P×A | ∀ n,F q.1 q.2 (u n)=G q.1 q.2 (u n)}=
        ⋂ n : ℕ,{q : P×A | F q.1 q.2 (u n)=G q.1 q.2 (u n)} by ext q; simp]
    exact MeasurableSet.iInter (fun n=>measurableSet_eq_fun (hFm (u n)) (hGm (u n)))
  have hOne : ∀ᵐ p ∂ρ,∀ᵐ a ∂τ,C p a :=
    h.mono (fun _ hp=>hp.mono (fun _ ha n=>congrFun ha (u n)))
  have hSwap : ∀ᵐ a ∂τ,∀ᵐ p ∂ρ,C p a := (Measure.ae_ae_comm hC).1 hOne
  filter_upwards [hSwap] with a ha
  filter_upwards [ha,hLegal] with p hp hP
  exact hd.equalizer (hFC p hP a) (hGC p hP a) (funext hp)

/-- Before the comparison, prove global H integrability by domination of
its true nonnegative side integrals by the two original squared-score
bills. No uniform bound over erased sides and no conditional fourth is
either needed or concluded. -/
theorem joint_clock_price {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (τ : Measure A) [SFinite τ] (K : Kernel A S) [IsSFiniteKernel K]
    (H W U : A×S→ℝ) (hH : Measurable H) (hH₀ : ∀z,0≤H z)
    (hW₀ : ∀z,0≤W z) (hU₀ : ∀z,0≤U z)
    (hW : Integrable W (τ ⊗ₘ K)) (hU : Integrable U (τ ⊗ₘ K)) (v : ℝ)
    (hSide : ∀ᵐ a ∂τ,
      Integrable (fun z=>H (a,z)) (K a) ∧
      (∫ z,H (a,z) ∂K a)≤(4*v^2)*
        ((∫ z,W (a,z) ∂K a)+4*v^2*(∫ z,U (a,z) ∂K a))) :
    Integrable H (τ ⊗ₘ K) ∧
      (∫ z,H z ∂τ ⊗ₘ K)≤(4*v^2)*
        ((∫ z,W z ∂τ ⊗ₘ K)+4*v^2*(∫ z,U z ∂τ ⊗ₘ K)) := by
  let I := fun a=>∫ z,H (a,z) ∂K a
  let A := fun a=>∫ z,W (a,z) ∂K a
  let B := fun a=>∫ z,U (a,z) ∂K a
  let b := 4*v^2
  have hA : Integrable A τ := by
    have h := ((Measure.integrable_compProd_iff hW.aestronglyMeasurable).mp hW).2
    simpa only [A,Real.norm_of_nonneg (hW₀ _)] using h
  have hB : Integrable B τ := by
    have h := ((Measure.integrable_compProd_iff hU.aestronglyMeasurable).mp hU).2
    simpa only [B,Real.norm_of_nonneg (hU₀ _)] using h
  have hBD : Integrable (fun a=>b*(A a+b*B a)) τ :=
    (hA.add (hB.const_mul b)).const_mul b
  have hP : ∀ᵐ a ∂τ,I a≤b*(A a+b*B a) := hSide.mono (fun _ h=>h.2)
  have hI : Integrable I τ := by
    refine hBD.mono' (hH.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable ?_
    exact hP.mono (fun a ha=>by
      rw [Real.norm_of_nonneg (integral_nonneg fun z=>hH₀ (a,z))]
      exact ha)
  have hHI : Integrable H (τ ⊗ₘ K) := by
    refine (Measure.integrable_compProd_iff hH.aestronglyMeasurable).mpr
      ⟨hSide.mono (fun _ h=>h.1),?_⟩
    simpa only [I,Real.norm_of_nonneg (hH₀ _)] using hI
  refine ⟨hHI,?_⟩
  calc
    _ = ∫ a,I a ∂τ := Measure.integral_compProd hHI
    _ ≤ ∫ a,b*(A a+b*B a) ∂τ := integral_mono_ae hI hBD hP
    _ = _ := by
      rw [integral_const_mul,integral_add hA (hB.const_mul b),integral_const_mul]
      change b*((∫ a,∫ z,W (a,z) ∂K a ∂τ)+b*(∫ a,∫ z,U (a,z) ∂K a ∂τ))=_
      rw [←Measure.integral_compProd hW,←Measure.integral_compProd hU]

end
end ColdStartV13.V0808DirectT4ClockJoin
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockJoin.swap_whole_spatial
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockJoin.joint_clock_price
#print axioms ColdStartV13.V0808DirectT4ClockJoin.joint_clock_price
