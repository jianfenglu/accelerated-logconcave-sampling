import ColdStartV13.ComparisonEndpointKernels
import ColdStartV13.EntropyJacobian

/-! Joint in history, current length, variance, and position: the
actual endpoint densities and the mollified reference densities
(including the reference zero-time Gibbs law). -/
namespace ColdStartV13.ComparisonEndpointDensities
open MeasureTheory ProbabilityTheory
open ColdStartV13.ComparisonEndpointKernels ColdStartV13.PhysicalLengthReplay
open ColdStartV13.PastShiftedPlane ColdStartV13.RandomLengthDisintegration
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.KineticReferencePair ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open scoped ENNReal
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem measurable_density_of_kernel (κ : Kernel A E) [IsMarkovKernel κ] {t : A→ℝ}
    (ht : Measurable t) :
    Measurable (fun z : A×E => density (κ z.1) (t z.1) z.2) := by
  let η : Kernel (A×E) E := κ.comap Prod.fst measurable_fst
  have hT : Measurable (fun z : (A×E)×E => t z.1.1) := ht.comp (measurable_fst.comp measurable_fst)
  have hb : Measurable (fun z : ℝ×(E×E) => weight z.1 z.2.1 z.2.2) := by unfold weight; fun_prop
  have hW : Measurable (fun z : (A×E)×E => weight (t z.1.1) z.1.2 z.2) :=
    hb.comp (hT.prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hN : StronglyMeasurable (fun z : A×E => normalizer (κ z.1) (t z.1) z.2) :=
    hW.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  have hC : Measurable (prefactor E) := by unfold prefactor; fun_prop
  exact (hC.comp (ht.comp measurable_fst)).mul hN.measurable

theorem endpointLaw_fst (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (b u : ℝ) :
    (endpointLaw Λ b u).fst = heatLaw Λ.fst (u+b^2) := by
  let γ := stdGaussian E
  let g := fun z : E×E => z.1+Real.sqrt (u+b^2) • z.2
  have hG : Measurable g := by unfold g; fun_prop
  have hM : Measurable (fun z : (E×E)×E =>
      (z.1.1+Real.sqrt (u+b^2) • z.2,z.1.1+Real.sqrt (u+b^2) • z.2-b • z.1.2)) := by fun_prop
  unfold endpointLaw heatLaw Measure.fst
  rw [Measure.map_map measurable_fst hM]
  change _ = (((Λ.map Prod.fst).prod γ).map g)
  have hmap := Measure.map_prod_map Λ γ measurable_fst measurable_id
  rw [Measure.map_id] at hmap
  rw [hmap,Measure.map_map hG (measurable_fst.prodMap measurable_id)]
  rfl

variable {p d : ℕ} {q L : ℝ}

theorem undoShift_preNoiseKernel (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (a : HistoryLength j) :
    (preNoiseKernel F n ξ j a).map (undoShift (a.2/2)) = pastPosition F n ξ j a.1 := by
  rw [preNoiseKernel,parameterMap_apply,phaseInputKernel_apply]
  have hM : Measurable (fun z => paramPreNoise F n j (a,z)) :=
    (paramPreNoise_measurable F n j).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map (by unfold undoShift; fun_prop) hM]
  have hC : (undoShift (a.2/2)) ∘ (fun z => paramPreNoise F n j (a,z)) =
      (Prod.fst ∘ Prod.fst : Phase d×ColdStartV13.ScheduledComparisonLaw.NoiseBlock p (n+1) d→Space d) := by
    funext z
    simp only [Function.comp_apply,paramPreNoise,beforeNoise,undoShift]
    exact add_sub_cancel_right _ _
  unfold pastPosition
  rw [hC,← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

def observedVariance {j : ℕ} (a : HistoryLengthVariance j) : ℝ := a.2+(a.1.2/2)^2

theorem observedVariance_measurable {j : ℕ} : Measurable (observedVariance (j:=j)) := by
  unfold observedVariance; fun_prop

theorem comparisonEndpointKernel_fst_eq_heat (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (j : ℕ) (a : HistoryLengthVariance j) :
    (comparisonEndpointKernel F n ξ j).fst a =
      heatLaw (preNoiseKernel F n ξ j a.1).fst (observedVariance a) := by
  rw [Kernel.fst_apply,comparisonEndpointKernel_apply]
  change (endpointLaw (preNoiseKernel F n ξ j a.1) (a.1.2/2) a.2).fst = _
  exact endpointLaw_fst _ _ _

theorem comparisonEndpointKernel_snd_eq_heat (F : Frame p q L (Space d)) (n : ℕ)
    (ξ : ℝ) (j : ℕ) (a : HistoryLengthVariance j) :
    (comparisonEndpointKernel F n ξ j).snd a =
      heatLaw (pastPosition F n ξ j a.1.1) (observedVariance a) := by
  rw [Kernel.snd_apply,comparisonEndpointKernel_apply]
  change (endpointLaw (preNoiseKernel F n ξ j a.1) (a.1.2/2) a.2).snd = _
  rw [endpointLaw_snd,undoShift_preNoiseKernel]
  rfl

def comparisonZDensity (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLengthVariance j×Space d) : ℝ :=
  density (preNoiseKernel F n ξ j z.1.1).fst (observedVariance z.1) z.2

def comparisonBDensity (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : HistoryLengthVariance j×Space d) : ℝ :=
  density (pastPosition F n ξ j z.1.1.1) (observedVariance z.1) z.2

theorem comparisonZDensity_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (comparisonZDensity F n ξ j) := by
  have h := measurable_density_of_kernel
    (((preNoiseKernel F n ξ j).fst).comap Prod.fst (measurable_fst (β:=ℝ)))
    (observedVariance_measurable (j:=j))
  change Measurable (fun z : HistoryLengthVariance j×Space d =>
    density (Measure.map Prod.fst ((preNoiseKernel F n ξ j) z.1.1)) (observedVariance z.1) z.2)
  simpa only [Kernel.comap_apply,Kernel.fst_apply] using h

theorem comparisonBDensity_measurable (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (comparisonBDensity F n ξ j) := by
  have ha : Measurable (fun a : HistoryLengthVariance j => a.1.1) :=
    measurable_fst.comp measurable_fst
  let : IsMarkovKernel (historyPositionKernel F n ξ j) := by unfold historyPositionKernel; infer_instance
  have h := measurable_density_of_kernel
    ((historyPositionKernel F n ξ j).comap (fun a : HistoryLengthVariance j => a.1.1) ha)
    (observedVariance_measurable (j:=j))
  change Measurable (fun z : HistoryLengthVariance j×Space d =>
    density (pastPosition F n ξ j z.1.1.1) (observedVariance z.1) z.2)
  simpa only [Kernel.comap_apply,historyPositionKernel_apply] using h

theorem comparisonZDensity_law (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {a : HistoryLengthVariance j} (ha : 0 < observedVariance a) :
    (comparisonEndpointKernel F n ξ j).fst a =
      densityLaw volume (fun x => comparisonZDensity F n ξ j (a,x)) := by
  rw [comparisonEndpointKernel_fst_eq_heat,heatLaw_eq_densityLaw _ ha]
  rfl

theorem comparisonBDensity_law (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (j : ℕ)
    {a : HistoryLengthVariance j} (ha : 0 < observedVariance a) :
    (comparisonEndpointKernel F n ξ j).snd a =
      densityLaw volume (fun x => comparisonBDensity F n ξ j (a,x)) := by
  rw [comparisonEndpointKernel_snd_eq_heat,heatLaw_eq_densityLaw _ ha]
  rfl

def referenceHeatDensity (V : E→ℝ) (z : ℝ×E) : ℝ :=
  if z.1 = 0 then normalizedDensity V z.2 else density (gibbs V) z.1 z.2

theorem referenceHeatDensity_measurable {V : E→ℝ} (hV : Continuous V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    Measurable (referenceHeatDensity V) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  have hC : Continuous (normalizedDensity V) := (Real.continuous_exp.comp hV.neg).div_const _
  have h := measurable_density_of_kernel (Kernel.const ℝ (gibbs V)) (t:=id) measurable_id
  unfold referenceHeatDensity
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hC.measurable.comp measurable_snd) (by simpa only [Kernel.const_apply,id_eq] using h)

theorem referenceHeatDensity_law {V : E→ℝ} (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {u : ℝ} (hu : 0 ≤ u) :
    heatLaw (gibbs V) u = densityLaw volume (fun x => referenceHeatDensity V (u,x)) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  rcases hu.eq_or_lt with rfl|hu
  · rw [ColdStartV13.HeatEndpoint.heatLaw_zero]
    simp only [referenceHeatDensity]
    rfl
  · rw [heatLaw_eq_densityLaw _ hu]
    simp only [referenceHeatDensity,ite_eq_right hu.ne']

end
end ColdStartV13.ComparisonEndpointDensities
