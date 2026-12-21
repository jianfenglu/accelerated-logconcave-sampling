import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticNextClock
import ColdStartV13.KineticTwoNoiseCurrent

/-! Identifying q₊ with the clock current of the same refreshed phase. -/
namespace ColdStartV13.KineticNextCurrent
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.KineticVariance ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticNextClock ColdStartV13.KineticTwoNoiseCurrent
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The output theorem uses the actual next-phase clock, with the
same chosen kernel at the next history and variance. The exact
fibre L² displacement premise follows from the selected transport
plan cost and actual phase/reference moments. -/
theorem physical_outgoing_eq_next_clock (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (hW : MemLp (Prod.snd : E×E→E) 2 Λ) {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (ξ ell : ℝ) (C : Kernel (ℝ×E) E) [IsMarkovKernel C] :
    let ν := refreshedPhaseLaw Λ b ξ
    let K := C.comap (fun x : E => (u,x)) measurable_prodMk_left
    let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
    let hZ' : Measurable Z' := by unfold Z' observe; fun_prop
    let M' := (ν.prod (stdGaussian E)) ⊗ₘ K.comap Z' hZ'
    let σ := Λ.prod (stdGaussian E)
    let Z := fun z : (E×E)×E => z.1.1+Real.sqrt (u+b^2) • z.2
    let hZ : Measurable Z := by dsimp only [Z]; fun_prop
    let M := σ ⊗ₘ K.comap Z hZ
    MemLp (fun z : ((E×E)×E)×E => Z' z.1-z.2) 2 M' →
    (∫ z : (((E×E)×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
        (refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)) ∂(M.prod (stdGaussian E)))/ell =
      clockCurrent ν Prod.fst Prod.snd C ell u := by
  dsimp only
  let γ := stdGaussian E
  let ν := refreshedPhaseLaw Λ b ξ
  let K := C.comap (fun x : E => (u,x)) measurable_prodMk_left
  let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
  have hZ' : Measurable Z' := by unfold Z' observe; fun_prop
  let M' := (ν.prod γ) ⊗ₘ K.comap Z' hZ'
  let σ := Λ.prod γ
  let Z := fun z : (E×E)×E => z.1.1+Real.sqrt (u+b^2) • z.2
  have hZ : Measurable Z := by unfold Z; fun_prop
  let M := σ ⊗ₘ K.comap Z hZ
  let σ₂ := Λ.prod (γ.prod γ)
  let Z₂ := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
  have hZ₂ : Measurable Z₂ := by unfold Z₂; fun_prop
  let M₂ := σ₂ ⊗ₘ K.comap Z₂ hZ₂
  change MemLp (fun z : ((E×E)×E)×E => Z' z.1-z.2) 2 M' →
    (∫ z : (((E×E)×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
        (refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)) ∂(M.prod γ))/ell =
      clockCurrent ν Prod.fst Prod.snd C ell u
  intro hD'
  have hTwo := outgoing_two_noises_eq Λ hb hu ξ K
  have hLaw := physical_next_clock_law Λ b u ξ K
  let Ψ := fun z : (((E×E)×(E×E))×E)×E =>
    ((Z₂ z.1.1,refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)),z.1.2)
  let Ψ' := fun z : ((E×E)×E)×E => ((Z' z.1,z.1.1.2),z.2)
  have hΨ : Measurable Ψ := by unfold Ψ; fun_prop
  have hΨ' : Measurable Ψ' := by unfold Ψ'; fun_prop
  let I := fun z : (E×E)×E => inner ℝ (z.1.1-z.2) z.1.2
  have hI : Measurable I := by unfold I; fun_prop
  change (M₂.prod γ).map Ψ = M'.map Ψ' at hLaw
  have hPair : (∫ z, I (Ψ z) ∂(M₂.prod γ)) = ∫ z, I (Ψ' z) ∂M' := by
    rw [← integral_map hΨ.aemeasurable hI.aestronglyMeasurable,
      hLaw,integral_map hΨ'.aemeasurable hI.aestronglyMeasurable]
  have hUse := hTwo.trans hPair
  let A := fun z : (E×E)×(E×E) =>
      (z.1.1+b • z.2.1,refresh ξ • (z.1.2+Real.sqrt ξ • z.2.2))
  have hA : Measurable A := by unfold A; fun_prop
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hg : MemLp (id : E→E) 2 γ := IsGaussian.memLp_two_id
  have hgref : MemLp (fun z : (E×E)×(E×E) => z.2.2) 2 (Λ.prod (γ.prod γ)) :=
    (hg.comp_snd γ).comp_snd Λ
  have hνP : MemLp (Prod.snd : E×E→E) 2 ν := by
    have h : MemLp (fun z : (E×E)×(E×E) => (refresh ξ) • (z.1.2+Real.sqrt ξ • z.2.2)) 2
        (Λ.prod (γ.prod γ)) := ((hW.comp_fst (γ.prod γ)).add (hgref.const_smul (Real.sqrt ξ))).const_smul _
    exact (memLp_map_measure_iff measurable_snd.stronglyMeasurable.aestronglyMeasurable hA.aemeasurable).2 h
  have hPM : MemLp (fun z : ((E×E)×E)×E => z.1.1.2) 2 M' :=
    (hνP.comp_fst γ).comp_measurePreserving
      ⟨measurable_fst,Measure.fst_compProd (ν.prod γ) (K.comap Z' hZ')⟩
  let D := fun z : ((E×E)×E)×E => Z' z.1-z.2
  let P := fun z : ((E×E)×E)×E => z.1.1.2
  have hIP : Integrable (fun z => I (Ψ' z)) M' :=
    (L2.integrable_inner (𝕜:=ℝ) (hD'.toLp D) (hPM.toLp P)).congr
      ((hD'.coeFn_toLp.and hPM.coeFn_toLp).mono fun z ⟨hz,hz'⟩ => by
        change inner ℝ (hD'.toLp D z) (hPM.toLp P z) = _
        rw [hz,hz'])
  rw [hUse,Measure.integral_compProd hIP]
  rfl

end
end ColdStartV13.KineticNextCurrent

#print axioms ColdStartV13.KineticNextCurrent.physical_outgoing_eq_next_clock

#assert_standard_axioms ColdStartV13.KineticNextCurrent.physical_outgoing_eq_next_clock
