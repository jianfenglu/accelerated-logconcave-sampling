import ColdStartV13.KineticSourceClockFamilyRead
import ColdStartV13.KineticSelectedClockBound
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.StandardAxiomAudit

/-! Actual common clock marginals and pullbacks. These original lift
identities are independent of the crossed-plane/current estimate. -/
namespace ColdStartV13.KineticSourceFixedCurrent
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticSourceClockFamily ColdStartV13.KineticSourceClockSelector
open ColdStartV13.KineticSelectedClockBound ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticVariancePlan ColdStartV13.KineticVariance
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section

section Lift

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace R]

/-- Ignoring the independent table tape gives exactly the incoming
phase current, not merely the same bound. -/
theorem incoming_clock_ignore_table (μ : Measure (E×E)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] (ell v : ℝ) :
    clockCurrent (μ.prod ν) (fun z => z.1.1) (fun z => z.1.2) C ell v =
      clockCurrent μ Prod.fst Prod.snd C ell v := by
  let γ := stdGaussian E
  let σ := (μ.prod ν).prod γ
  let M := fun z : ((E×E)×R)×E => (z.1.1,z.2)
  let K := C.comap (fun z : (E×E)×E => (v,observe Prod.fst v z))
    (by unfold observe; fun_prop)
  let Φ := fun z : ((E×E)×E)×E =>
    inner ℝ (observe Prod.fst v z.1-z.2) z.1.1.2
  have hΦ : Measurable Φ := by unfold Φ observe; fun_prop
  have hI := hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  have hMeas : Measurable M := measurable_fst.fst.prodMk measurable_snd
  have hP : σ.map M = μ.prod γ := by
    have H := Measure.map_prod_map (μ.prod ν) γ measurable_fst measurable_id
    rw [Measure.map_id,Measure.map_fst_prod,measure_univ,one_smul] at H
    exact H.symm
  have hJ := integral_map (hMeas.aemeasurable (μ:=σ)) hI.aestronglyMeasurable
  rw [hP] at hJ
  change (∫ z, (fun y => ∫ w, Φ (y,w) ∂K y) (M z) ∂σ)/ell =
    (∫ z, ∫ y, Φ (z,y) ∂K z ∂(μ.prod γ))/ell
  rw [← hJ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An actual lifted plan with finite second moments on both endpoint
marginals has square-integrable displacement on the original tape. -/
theorem lifted_plan_displacement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Kernel E E) [IsMarkovKernel K]
    {Y : Ω→E} (hY : Measurable Y)
    (hx : MemLp id 2 (μ.map Y)) (hy : MemLp id 2 (μ.map Y ⊗ₘ K).snd) :
    MemLp (fun z : Ω×E => Y z.1-z.2) 2 (μ ⊗ₘ K.comap Y hY) := by
  let Γ := μ.map Y ⊗ₘ K
  let Z := fun z : Ω×E => (Y z.1,z.2)
  have hZ : Measurable Z := (hY.comp measurable_fst).prodMk measurable_snd
  have hΓ := draw_transport_law μ hY K
  change (μ ⊗ₘ K.comap Y hY).map Z = Γ at hΓ
  have hS : Γ.fst = μ.map Y := Measure.fst_compProd _ _
  have hD : MemLp (fun z : E×E => z.1-z.2) 2 Γ :=
    ((hS.symm ▸ hx).comp_of_map measurable_fst.aemeasurable).sub
      (hy.comp_of_map measurable_snd.aemeasurable)
  exact hD.comp_measurePreserving ⟨hZ,hΓ⟩

end Lift

variable {p d : ℕ} {q L : ℝ}

/-- Source position second moment in every variance clock. -/
theorem phaseClockMeasure_memLp (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (h : ℕ→ℝ×ℝ) (v : ℝ) :
    MemLp id 2 (phaseClockMeasure F n ξ j h v) := by
  unfold phaseClockMeasure
  rw [← clockSeedMap_law F n ξ j h v]
  have hm : Measurable (fun a => clockSeedMap F n ξ j ((pastLengths j h,v),a)) :=
    (clockSeedMap_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).2
    (clockSeedMap_memLp_realized F n ξ j h v)

end
end ColdStartV13.KineticSourceFixedCurrent

#assert_standard_axioms ColdStartV13.KineticSourceFixedCurrent.incoming_clock_ignore_table
#assert_standard_axioms ColdStartV13.KineticSourceFixedCurrent.lifted_plan_displacement
#assert_standard_axioms ColdStartV13.KineticSourceFixedCurrent.phaseClockMeasure_memLp
