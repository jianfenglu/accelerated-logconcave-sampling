import ColdStartV13.KineticClockRearrangement
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.KineticVariance

/-! The physical outgoing current is the next-step clock current. -/
namespace ColdStartV13.KineticNextClock
open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.KineticVariance ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticClockRearrangement
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Actual post-step phase law from the shifted pre-noise phase Λ.
The physical position noise and the momentum refresh noise are
independent exactly as in the source update. -/
def refreshedPhaseLaw (Λ : Measure (E×E)) (b ξ : ℝ) : Measure (E×E) :=
  (Λ.prod ((stdGaussian E).prod (stdGaussian E))).map
    (fun z : (E×E)×(E×E) =>
      (z.1.1+b • z.2.1,refresh ξ • (z.1.2+Real.sqrt ξ • z.2.2)))

theorem two_noise_observation_phase_law (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (b u ξ : ℝ) :
    let σ := Λ.prod ((stdGaussian E).prod (stdGaussian E))
    let Z := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
    let ZP := fun z : ((E×E)×(E×E))×E =>
      (Z z.1,refresh ξ • (z.1.1.2+Real.sqrt ξ • z.2))
    ((σ.prod (stdGaussian E)).map ZP) =
      ((refreshedPhaseLaw Λ b ξ).prod (stdGaussian E)).map
        (fun z : (E×E)×E => (observe (id : E→E) u (z.1.1,z.2),z.1.2)) := by
  dsimp only
  let γ := stdGaussian E
  let σ := Λ.prod (γ.prod γ)
  let U := fun z : (E×E)×(E×E) =>
    (z.1.1+b • z.2.1,refresh ξ • (z.1.2+Real.sqrt ξ • z.2.2))
  have hU : Measurable U := by unfold U; fun_prop
  let V := fun z : (E×E)×E => (z.1.1+Real.sqrt u • z.2,z.1.2)
  have hV : Measurable V := by unfold V; fun_prop
  let S := fun z : ((E×E)×(E×E))×E => ((z.1.1,(z.1.2.1,z.2)),z.1.2.2)
  have hS : MeasurePreserving S (σ.prod γ) (σ.prod γ) :=
    measurePreserving_swap_fresh Λ γ
  have hM : (refreshedPhaseLaw Λ b ξ).prod γ = (σ.prod γ).map (Prod.map U id) := by
    simpa only [refreshedPhaseLaw,σ,γ,Measure.map_id] using
      (Measure.map_prod_map σ γ hU measurable_id)
  change _ = ((refreshedPhaseLaw Λ b ξ).prod γ).map V
  rw [hM,Measure.map_map hV (hU.prodMap measurable_id)]
  nth_rw 2 [← hS.map_eq]
  rw [Measure.map_map (hV.comp (hU.prodMap measurable_id)) hS.measurable]
  rfl

/-- Equality of the full retained (observed next position, refreshed
momentum, moved next position) measure. Hence the raw outgoing
current of the kinetic comparison is the same moment as the next
step's current using the *same* clock kernel at the next variance. -/
theorem physical_next_clock_law (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (b u ξ : ℝ) (C : Kernel E E) [IsMarkovKernel C] :
    let σ := Λ.prod ((stdGaussian E).prod (stdGaussian E))
    let Z := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
    let hZ : Measurable Z := by dsimp only [Z]; fun_prop
    let M := σ ⊗ₘ C.comap Z hZ
    let ψ := fun z : (((E×E)×(E×E))×E)×E =>
      ((Z z.1.1,refresh ξ • (z.1.1.1.2+Real.sqrt ξ • z.2)),z.1.2)
    let ν := refreshedPhaseLaw Λ b ξ
    let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
    let hZ' : Measurable Z' := by unfold Z' observe; fun_prop
    let M' := (ν.prod (stdGaussian E)) ⊗ₘ C.comap Z' hZ'
    let ψ' := fun z : ((E×E)×E)×E => ((Z' z.1,z.1.1.2),z.2)
    ((M.prod (stdGaussian E)).map ψ) = M'.map ψ' := by
  dsimp only
  let γ := stdGaussian E
  let σ := Λ.prod (γ.prod γ)
  let Z := fun z : (E×E)×(E×E) => z.1.1+b • z.2.1+Real.sqrt u • z.2.2
  have hZ : Measurable Z := by unfold Z; fun_prop
  let κ := C.comap Z hZ
  let M := σ ⊗ₘ κ
  let ν := refreshedPhaseLaw Λ b ξ
  let Z' := fun z : (E×E)×E => observe (id : E→E) u (z.1.1,z.2)
  have hZ' : Measurable Z' := by unfold Z' observe; fun_prop
  let M' := (ν.prod γ) ⊗ₘ C.comap Z' hZ'
  have hPMap : Measurable (fun z : (E×E)×(E×E) =>
      (z.1.1+b • z.2.1,refresh ξ • (z.1.2+Real.sqrt ξ • z.2.2))) := by fun_prop
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hPMap.aemeasurable).mpr inferInstance
  let Φ := fun z : ((E×E)×(E×E))×E => (Z z.1,refresh ξ • (z.1.1.2+Real.sqrt ξ • z.2))
  let Φ' := fun z : (E×E)×E => (Z' z,z.1.2)
  have hΦ : Measurable Φ := by unfold Φ; fun_prop
  have hΦ' : Measurable Φ' := by unfold Φ'; fun_prop
  let C' : Kernel (E×E) E := C.comap Prod.fst measurable_fst
  let Ψ := fun z : (((E×E)×(E×E))×E)×E => ((z.1.1,z.2),z.1.2)
  have hΨ : Measurable Ψ := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  let F := fun z : (((E×E)×(E×E))×E)×E => (Φ z.1,z.2)
  have hF : Measurable F := (hΦ.comp measurable_fst).prodMk measurable_snd
  have hh : κ.comap (Prod.fst : ((E×E)×(E×E))×E→(E×E)×(E×E)) measurable_fst =
      C'.comap Φ hΦ := by
    ext x t
    simp only [κ,C',Kernel.comap_apply]
    rfl
  have hh' : C.comap Z' hZ' = C'.comap Φ' hΦ' := by
    ext x t
    simp only [C',Kernel.comap_apply]
    rfl
  have hRearr : (M.prod γ).map Ψ = (σ.prod γ) ⊗ₘ κ.comap Prod.fst measurable_fst :=
    draw_then_fresh σ γ κ
  have hFmap := map_draw (σ.prod γ) hΦ C'
  have hFmap' := map_draw (ν.prod γ) hΦ' C'
  have hZP := two_noise_observation_phase_law Λ b u ξ
  change (σ.prod γ).map Φ = (ν.prod γ).map Φ' at hZP
  change (M.prod γ).map (F ∘ Ψ) = M'.map (fun z => (Φ' z.1,z.2))
  rw [← Measure.map_map hF hΨ,hRearr,hh,hFmap,hZP]
  unfold M'
  rw [hh',hFmap']

end
end ColdStartV13.KineticNextClock

#print axioms ColdStartV13.KineticNextClock.physical_next_clock_law
