import ColdStartV13.VisitPathMetric
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Kernel joint convexity for the exact v13 transport cost. Duality
avoids any measurable selection of optimal couplings. -/
namespace ColdStartV13.VisitPathKernel

open MeasureTheory ProbabilityTheory
open ColdStartV13.TransportFromLSI ColdStartV13.VisitPathMetric
open scoped ENNReal BoundedContinuousFunction ProbabilityTheory

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [SecondCountableTopology E] in
private theorem integral_bounded (p : Measure E) [IsProbabilityMeasure p] (f : E→ᵇ ℝ) :
    Integrable f p := Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
  (Filter.Eventually.of_forall f.norm_coe_le_norm)

omit [SecondCountableTopology E] in
private theorem integral_kernel_mix (p : Measure E) [IsProbabilityMeasure p]
    (K : Kernel E E) [IsMarkovKernel K] (f : E→ᵇ ℝ) :
    ∫ x, f x ∂(K ∘ₘ p) = ∫ y, ∫ x, f x ∂K y ∂p := by
  have h := Kernel.integral_comp (κ := Kernel.const Unit p) (η := K) (a := ())
    (show Integrable f ((K ∘ₖ Kernel.const Unit p) ()) from by
      rw [← Measure.comp_eq_comp_const_apply]
      exact integral_bounded _ f)
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] using h

omit [SecondCountableTopology E] [BorelSpace E] in
private theorem integral_kernel_bounded (K : Kernel E E) [IsMarkovKernel K]
    (f : E→ᵇ ℝ) (x : E) : ‖∫ y, f y ∂K x‖ ≤ ‖f‖ := by
  simpa using (norm_integral_le_of_norm_le_const (μ := K x)
    (Filter.Eventually.of_forall f.norm_coe_le_norm))

/-- Integrate the pointwise contraction through any input coupling. The
target second moments are the exact domain of the existing duality
theorem, and no near-optimal-coupling selector enters the proof. -/
theorem half_cost_kernel_nonexpansive (K : Kernel E E) [IsMarkovKernel K]
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 (K ∘ₘ p)) (hq : MemLp (fun x : E => x) 2 (K ∘ₘ q))
    (hK : ∀ x y, primalHalfW2Sq (K x) (K y) ≤ ENNReal.ofReal (halfQuadraticCost x y)) :
    primalHalfW2Sq (K ∘ₘ p) (K ∘ₘ q) ≤ primalHalfW2Sq p q := by
  rw [ColdStartV13.QuadraticTransportDuality.quadratic_Kantorovich_duality _ _ hp hq]
  unfold dualHalfW2Sq primalHalfW2Sq
  refine iSup_le fun fg => le_iInf fun π => ?_
  let f := fg.1.1
  let g := fg.1.2
  let A (x : E) := ∫ z, g z ∂K x
  let B (x : E) := ∫ z, f z ∂K x
  have hA : StronglyMeasurable A := g.continuous.stronglyMeasurable.integral_kernel
  have hB : StronglyMeasurable B := f.continuous.stronglyMeasurable.integral_kernel
  let M : Measure (E×E) := π.1
  have hMp : IsProbabilityMeasure M := by
    constructor
    have hh := congrArg (fun ρ : Measure E => ρ Set.univ) π.2.1
    simpa only [M,Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using hh
  let := hMp
  let H (z : E×E) := A z.1-B z.2
  have hA' : Integrable (fun z : E×E => A z.1) M :=
    Integrable.of_bound (hA.comp_measurable measurable_fst).aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun z => integral_kernel_bounded K g z.1)
  have hB' : Integrable (fun z : E×E => B z.2) M :=
    Integrable.of_bound (hB.comp_measurable measurable_snd).aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun z => integral_kernel_bounded K f z.2)
  have hH : Integrable H M := hA'.sub hB'
  have hHM : Measurable H := (hA.measurable.comp measurable_fst).sub (hB.measurable.comp measurable_snd)
  have hmax : Integrable (fun z => max (H z) 0) M := hH.norm.mono'
    (hHM.max measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hEq :
      (∫ x, g x ∂(K ∘ₘ p))-(∫ y, f y ∂(K ∘ₘ q)) = ∫ z, H z ∂M := by
    rw [integral_kernel_mix p K g,integral_kernel_mix q K f]
    have hfπ : M.map Prod.fst = p := π.2.1
    have hsπ : M.map Prod.snd = q := π.2.2
    rw [← hfπ,← hsπ,integral_map_of_stronglyMeasurable measurable_fst hA,
      integral_map_of_stronglyMeasurable measurable_snd hB]
    exact (integral_sub hA' hB').symm
  change ENNReal.ofReal ((∫ x, g x ∂(K ∘ₘ p))-(∫ y, f y ∂(K ∘ₘ q))) ≤ _
  rw [hEq]
  refine (ENNReal.ofReal_le_ofReal (integral_mono hH hmax (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hmax
    (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro z
  have hpt : ENNReal.ofReal (H z) ≤ ENNReal.ofReal (halfQuadraticCost z.1 z.2) := by
    have hd : ENNReal.ofReal (H z) ≤ dualHalfW2Sq (K z.1) (K z.2) := by
      exact le_iSup (fun fg : {fg : (E→ᵇ ℝ)×(E→ᵇ ℝ) // AdmissiblePair fg.1 fg.2} =>
        ENNReal.ofReal ((∫ x, fg.1.2 x ∂K z.1) - ∫ y, fg.1.1 y ∂K z.2)) fg
    exact hd.trans ((ColdStartV13.QuadraticDualityBridge.dualHalfW2Sq_le_primalHalfW2Sq _ _).trans (hK _ _))
  change ENNReal.ofReal (max (H z) 0) ≤ _
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_le hpt bot_le

theorem distance_kernel_nonexpansive (K : Kernel E E) [IsMarkovKernel K]
    (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 (K ∘ₘ p)) (hq : MemLp (fun x : E => x) 2 (K ∘ₘ q))
    (hK : ∀ x y, primalHalfW2Sq (K x) (K y) ≤ ENNReal.ofReal (halfQuadraticCost x y)) :
    distance (K ∘ₘ p) (K ∘ₘ q) ≤ distance p q := by
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2), ENNReal.rpow_two, ENNReal.rpow_two,
    distance_sq _ _,distance_sq _ _]
  have hh := half_cost_kernel_nonexpansive K p q hp hq hK
  gcongr

variable [StandardBorelSpace E] [Nonempty E]

/-- Linear accumulation of real local RMS budgets, with no factor
depending on dimension or depth. Both chains are actual probability
measures; the exact one composes the genuine kernels. The local RMS
can be supplied by `distance_le_map` from the same-seed fit. -/
theorem accumulate_path (K : ℕ→Kernel E E) (approx exactLaw : ℕ→Measure E)
    [∀ i, IsMarkovKernel (K i)] [∀ i, IsProbabilityMeasure (approx i)]
    [∀ i, IsProbabilityMeasure (exactLaw i)] (η : ℕ→ℝ) (n : ℕ)
    (hη : ∀ i<n, 0≤η i)
    (h0 : approx 0=exactLaw 0)
    (hexact : ∀ i<n, exactLaw (i+1) = K i ∘ₘ exactLaw i)
    (happrox : ∀ i<n, distance (approx (i+1)) (K i ∘ₘ approx i) ≤ ENNReal.ofReal (η i))
    (hmA : ∀ i<n, MemLp (fun x : E => x) 2 (K i ∘ₘ approx i))
    (hmB : ∀ i<n, MemLp (fun x : E => x) 2 (K i ∘ₘ exactLaw i))
    (hK : ∀ i<n, ∀ x y, primalHalfW2Sq (K i x) (K i y) ≤
      ENNReal.ofReal (halfQuadraticCost x y)) :
    distance (approx n) (exactLaw n) ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, η i) := by
  have acc (j : ℕ) (hj : j≤n) :
      distance (approx j) (exactLaw j) ≤ ENNReal.ofReal (∑ i ∈ Finset.range j, η i) := by
    induction j with
    | zero => simp [h0,distance_self]
    | succ j ih =>
      have hlt : j<n := by omega
      have hRest : 0 ≤ ∑ i ∈ Finset.range j, η i :=
        Finset.sum_nonneg fun i hi => hη i ((Finset.mem_range.mp hi).trans hlt)
      rw [hexact j hlt,Finset.sum_range_succ, ENNReal.ofReal_add hRest (hη j hlt)]
      refine (distance_triangle (approx (j+1)) (K j ∘ₘ approx j)
        (K j ∘ₘ exactLaw j)).trans ?_
      rw [add_comm]
      exact add_le_add ((distance_kernel_nonexpansive (K j) (approx j) (exactLaw j)
        (hmA j hlt) (hmB j hlt) (hK j hlt)).trans (ih hlt.le)) (happrox j hlt)
  exact acc n le_rfl

end
end ColdStartV13.VisitPathKernel


#print axioms ColdStartV13.VisitPathKernel.half_cost_kernel_nonexpansive
#print axioms ColdStartV13.VisitPathKernel.accumulate_path
