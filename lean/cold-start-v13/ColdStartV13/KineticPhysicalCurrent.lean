import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticMarkovProjection
import ColdStartV13.HeatPosteriorJointMoments

/-! The physical force term tested against the randomized noisy displacement. -/
namespace ColdStartV13.KineticPhysicalCurrent
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.KineticMarkovProjection ColdStartV13.OUMarkov
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [mE : MeasurableSpace E] [BorelSpace E]

/-- Appending true independent Gaussian noise and then drawing B′ via
the transport kernel preserves the tested projection of P−W to X. -/
theorem crossed_force_markov (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X f : Ω→E} (hX : Measurable X) (hf : MemLp f 2 μ) (v b : ℝ) (g : E→E)
    (hg : (μ[f | mE.comap X]) =ᵐ[μ] (fun ω => b • g (X ω)))
    (K : Kernel E E) [IsMarkovKernel K] :
    let σ := μ.prod (stdGaussian E)
    let Y := fun z : Ω×E => X z.1+Real.sqrt v • z.2
    let hY : Measurable Y := by dsimp only [Y]; fun_prop
    let P := σ ⊗ₘ K.comap Y hY
    let d := fun z : (Ω×E)×E => Y z.1-z.2
    MemLp d 2 P →
      (∫ z, inner ℝ (d z) (f z.1.1) ∂P) = b*(∫ z, inner ℝ (d z) (g (X z.1.1)) ∂P) := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let σ := μ.prod (stdGaussian E)
  let Y := fun z : Ω×E => X z.1+Real.sqrt v • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  let P := σ ⊗ₘ K.comap Y hY
  let d := fun z : (Ω×E)×E => Y z.1-z.2
  change MemLp d 2 P → _
  intro hd
  let XN := fun z : Ω×E => (X z.1,z.2)
  have hXN : Measurable XN := (hX.comp measurable_fst).prodMk measurable_snd
  let obs := fun z : E×E => z.1+Real.sqrt v • z.2
  have hobs : Measurable obs := by unfold obs; fun_prop
  let K' := K.comap obs hobs
  have hK : K'.comap XN hXN = K.comap Y hY := by
    ext z u
    simp only [K', Kernel.comap_apply]
    rfl
  have hD : StronglyMeasurable[((mE.prod mE).prod mE).comap
    (fun z : (Ω×E)×E => (XN z.1,z.2))] d := by
    have hF : Measurable (fun z : (E×E)×E => obs z.1-z.2) := by fun_prop
    exact hF.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hd' : MemLp d 2 (σ ⊗ₘ K'.comap XN hXN) := by rw [hK]; exact hd
  have he := current_tested_append σ hXN K' (hf.comp_fst (stdGaussian E)) hD hd'
  rw [hK] at he
  have hM : (mE.prod mE).comap XN = (mE.comap X).prod mE := by
    change (mE.prod mE).comap (Prod.map X id) = _
    rw [MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
  change (∫ z, inner ℝ (d z) (f z.1.1) ∂P) =
    ∫ z, inner ℝ (d z) (σ[f ∘ Prod.fst | (mE.prod mE).comap XN] z.1) ∂P at he
  rw [hM] at he
  have hQ := condExp_prod_fst (ν:=stdGaussian E) hX.comap_le (hf.integrable (by norm_num))
  have hπ : MeasurePreserving (Prod.fst : (Ω×E)×E→Ω×E) P σ :=
    ⟨measurable_fst,Measure.fst_compProd σ (K.comap Y hY)⟩
  have hρ : MeasurePreserving (Prod.fst : Ω×E→Ω) σ μ :=
    ⟨measurable_fst,by unfold σ; rw [← Measure.fst, Measure.fst_prod]⟩
  have hG := hπ.quasiMeasurePreserving.ae_eq_comp
    (hQ.trans (hρ.quasiMeasurePreserving.ae_eq_comp hg))
  calc
    (∫ z, inner ℝ (d z) (f z.1.1) ∂P) =
        ∫ z, inner ℝ (d z) (σ[f ∘ Prod.fst | (mE.comap X).prod mE] z.1) ∂P := he
    _ = ∫ z, b*inner ℝ (d z) (g (X z.1.1)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hG] with z hz
      change σ[f ∘ Prod.fst | (mE.comap X).prod mE] z.1 = b • g (X z.1.1) at hz
      rw [hz,inner_smul_right]
    _ = _ := integral_const_mul b _

end
end ColdStartV13.KineticPhysicalCurrent

#print axioms ColdStartV13.KineticPhysicalCurrent.crossed_force_markov

#assert_standard_axioms ColdStartV13.KineticPhysicalCurrent.crossed_force_markov
