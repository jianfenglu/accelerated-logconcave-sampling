import ColdStartV13.HeatLawSemigroup
import ColdStartV13.TransportFromLSI
import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# A measurable family of lifted variance-grid transport plans

Only the grid-point couplings are chosen. Between adjacent grid points,
the already chosen plan receives the same independent Gaussian increment
in both coordinates. This preserves its quadratic cost, keeps the
marginals exact, and gives one Markov kernel in the variance parameter.
-/
namespace ColdStartV13.KineticVariancePlan
open MeasureTheory ProbabilityTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup
open ColdStartV13.TransportFromLSI
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def planCost (γ : Measure (E×E)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂γ

def gridIndex (δ t : ℝ) : ℕ := Nat.floor (t/δ)

def gridTime (δ t : ℝ) : ℝ := δ*gridIndex δ t

theorem gridIndex_measurable (δ : ℝ) : Measurable (gridIndex δ) := by
  have hfloor : Measurable (Nat.floor : ℝ→ℕ) := by
    apply measurable_to_countable
    intro x
    by_cases h : ⌊x⌋₊ = 0
    · simpa only [h,Set.preimage,Set.mem_singleton_iff,Nat.floor_eq_zero] using
        (show MeasurableSet {x : ℝ | x < 1} from measurableSet_Iio)
    · rw [Nat.preimage_floor_of_ne_zero h]
      exact measurableSet_Ico
  exact hfloor.comp (measurable_id.div_const δ)

theorem gridTime_measurable (δ : ℝ) : Measurable (gridTime δ) := by
  unfold gridTime
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (gridIndex_measurable δ)).const_mul δ

theorem gridTime_bounds {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ gridTime δ t ∧ gridTime δ t ≤ t ∧ t-gridTime δ t < δ := by
  unfold gridTime gridIndex
  have hl := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have hh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t/δ))
  refine ⟨by positivity,?_⟩
  constructor
  · simpa only [mul_comm δ] using hl
  · nlinarith only [hh]

/-- The actual common-noise lift of both coordinates of a plan. -/
def heatPlan (γ : Measure (E×E)) (v : ℝ) : Measure (E×E) :=
  (γ.prod (stdGaussian E)).map
    (fun z : (E×E)×E => (z.1.1+Real.sqrt v • z.2,z.1.2+Real.sqrt v • z.2))

theorem heatPlan_marginals (γ : Measure (E×E)) [IsProbabilityMeasure γ] (v : ℝ) :
    (heatPlan γ v).fst = heatLaw γ.fst v ∧ (heatPlan γ v).snd = heatLaw γ.snd v := by
  let Γ := stdGaussian E
  let F := fun z : (E×E)×E => (z.1.1+Real.sqrt v • z.2,z.1.2+Real.sqrt v • z.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hA : Measurable (fun z : E×E => z.1+Real.sqrt v • z.2) := by fun_prop
  constructor
  · have hC : ((γ.map Prod.fst).prod Γ) = (γ.prod Γ).map (Prod.map Prod.fst id) := by
      conv_lhs => rw [← Measure.map_id (μ:=Γ)]
      exact Measure.map_prod_map _ _ measurable_fst measurable_id
    change ((γ.prod Γ).map F).map Prod.fst = _
    rw [Measure.map_map measurable_fst hF]
    change _ = (((γ.map Prod.fst).prod Γ).map _)
    rw [hC,Measure.map_map hA (measurable_fst.prodMap measurable_id)]
    rfl
  · have hC : ((γ.map Prod.snd).prod Γ) = (γ.prod Γ).map (Prod.map Prod.snd id) := by
      conv_lhs => rw [← Measure.map_id (μ:=Γ)]
      exact Measure.map_prod_map _ _ measurable_snd measurable_id
    change ((γ.prod Γ).map F).map Prod.snd = _
    rw [Measure.map_map measurable_snd hF]
    change _ = (((γ.map Prod.snd).prod Γ).map _)
    rw [hC,Measure.map_map hA (measurable_snd.prodMap measurable_id)]
    rfl

theorem heatPlan_cost (γ : Measure (E×E)) [IsProbabilityMeasure γ] (v : ℝ) :
    planCost (heatPlan γ v) = planCost γ := by
  let Γ := stdGaussian E
  let F := fun z : (E×E)×E => (z.1.1+Real.sqrt v • z.2,z.1.2+Real.sqrt v • z.2)
  have hF : Measurable F := by unfold F; fun_prop
  let g := fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hg : Measurable g := by unfold g halfQuadraticCost; fun_prop
  change (∫⁻ z, g z ∂(γ.prod Γ).map F) = _
  rw [lintegral_map hg hF]
  have H : (fun z => g (F z)) = fun z => g z.1 := by
    funext z
    simp only [F,g,halfQuadraticCost,add_sub_add_right_eq_sub]
  rw [H]
  have hG : Measurable (fun z : (E×E)×E => g z.1) := hg.comp measurable_fst
  rw [lintegral_prod _ hG.aemeasurable]
  simp [planCost,g]

private theorem gridLift_map_measurable (δ : ℝ) :
    Measurable (fun z : ℝ×((E×E)×E) =>
      (z.2.1.1 + Real.sqrt (z.1-gridTime δ z.1) • z.2.2,
        z.2.1.2 + Real.sqrt (z.1-gridTime δ z.1) • z.2.2)) := by
  have h : Measurable (fun t : ℝ => Real.sqrt (t-gridTime δ t)) :=
    Real.continuous_sqrt.measurable.comp (measurable_id.sub (gridTime_measurable δ))
  exact ((measurable_fst.comp (measurable_fst.comp measurable_snd)).add
    ((h.comp measurable_fst).smul (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).add
        ((h.comp measurable_fst).smul (measurable_snd.comp measurable_snd)))

def countablePlan (π : ℕ→ProbabilityMeasure (E×E)) : Kernel ℕ (E×E) :=
  Kernel.ofFunOfCountable (fun n => (π n : Measure (E×E)))

instance countablePlan_markov (π : ℕ→ProbabilityMeasure (E×E)) :
    IsMarkovKernel (countablePlan π) :=
  ⟨fun n => inferInstanceAs (IsProbabilityMeasure (π n : Measure (E×E)))⟩

def variancePlanKernel (δ : ℝ) (π : ℕ→ProbabilityMeasure (E×E)) : Kernel ℝ (E×E) :=
  (Kernel.id ×ₖ
    (((countablePlan π).comap (gridIndex δ) (gridIndex_measurable δ)) ×ₖ
      Kernel.const ℝ (stdGaussian E))).map
    (fun z : ℝ×((E×E)×E) =>
      (z.2.1.1+Real.sqrt (z.1-gridTime δ z.1) • z.2.2,
        z.2.1.2+Real.sqrt (z.1-gridTime δ z.1) • z.2.2))

theorem variancePlanKernel_apply (δ t : ℝ) (π : ℕ→ProbabilityMeasure (E×E)) :
    variancePlanKernel δ π t = heatPlan (π (gridIndex δ t)) (t-gridTime δ t) := by
  rw [variancePlanKernel,Kernel.map_apply _ (gridLift_map_measurable δ),Kernel.prod_apply,
    Kernel.id_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map (gridLift_map_measurable δ) measurable_prodMk_left]
  rfl

instance variancePlanKernel_markov (δ : ℝ) (π : ℕ→ProbabilityMeasure (E×E)) :
    IsMarkovKernel (variancePlanKernel δ π) :=
  Kernel.IsMarkovKernel.map _ (gridLift_map_measurable δ)

/-- Exact marginals and pointwise cost of the measurable grid selector. -/
theorem variancePlanKernel_spec (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (π : ℕ→ProbabilityMeasure (E×E))
    (hp : ∀ n, (π n : Measure (E×E)).fst = heatLaw p (δ*n) ∧ (π n : Measure (E×E)).snd = heatLaw q (δ*n)) :
    (variancePlanKernel δ π t).fst = heatLaw p t ∧
    (variancePlanKernel δ π t).snd = heatLaw q t ∧
    planCost (variancePlanKernel δ π t) = planCost (π (gridIndex δ t) : Measure (E×E)) := by
  let i := gridIndex δ t
  let u := gridTime δ t
  have hu := gridTime_bounds hδ ht
  have hπx : (π i : Measure (E×E)).fst = heatLaw p u := (hp i).1
  have hπy : (π i : Measure (E×E)).snd = heatLaw q u := (hp i).2
  have hAdd (a : Measure E) [IsProbabilityMeasure a] :
      heatLaw (heatLaw a u) (t-u) = heatLaw a t := by
    rw [heatLaw_add a hu.1 (sub_nonneg.mpr hu.2.1),add_sub_cancel]
  rw [variancePlanKernel_apply]
  change (heatPlan (π i : Measure (E×E)) (t-u)).fst = _ ∧ (heatPlan (π i : Measure (E×E)) (t-u)).snd = _ ∧ _
  exact ⟨(heatPlan_marginals (π i : Measure (E×E)) (t-u)).1.trans (hπx.symm ▸ hAdd p),
    (heatPlan_marginals (π i : Measure (E×E)) (t-u)).2.trans (hπy.symm ▸ hAdd q),heatPlan_cost (π i : Measure (E×E)) (t-u)⟩

end
end ColdStartV13.KineticVariancePlan

#print axioms ColdStartV13.KineticVariancePlan.variancePlanKernel_markov
#print axioms ColdStartV13.KineticVariancePlan.variancePlanKernel_spec
