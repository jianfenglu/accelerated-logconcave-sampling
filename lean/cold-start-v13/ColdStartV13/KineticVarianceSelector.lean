import ColdStartV13.KineticVarianceModulus
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Uniform measurable near-optimal quadratic transport along the heat clock

This avoids jointly choosing Brenier maps: select countably many plans,
extend by common noise, then bound the cost error using backward
posterior gluing. The final kernel is jointly disintegrable in variance
and source position.
-/
namespace ColdStartV13.KineticVarianceSelector
open MeasureTheory ProbabilityTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.TransportFromLSI
open ColdStartV13.KineticVariancePlan ColdStartV13.KineticVarianceModulus
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Apply the backward estimate to the true infimum, without assuming
the infimum attained. -/
theorem backward_transport_cost_le (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {r τ ε : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    primalHalfW2Sq (heatLaw p r) (heatLaw q r) ≤
      ENNReal.ofReal (1+ε)*primalHalfW2Sq (heatLaw p (r+τ)) (heatLaw q (r+τ)) +
      ENNReal.ofReal (2*(1+ε⁻¹)*τ)*gaussianSecond E := by
  conv_rhs => unfold primalHalfW2Sq
  rw [ENNReal.mul_iInf_of_ne (by positivity) ENNReal.ofReal_ne_top,ENNReal.iInf_add]
  apply le_iInf
  intro γ
  have hγ : IsProbabilityMeasure γ.1 := by
    let : IsProbabilityMeasure (heatLaw p (r+τ)) := isProbabilityMeasure_heatLaw p (r+τ)
    exact ⟨by rw [← Measure.fst_univ,γ.2.1,measure_univ]⟩
  exact backward_plan_cost_le p q hr hτ hε γ.1 γ.2.1 γ.2.2

omit [BorelSpace E] in
private theorem product_cost_finite (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp id 2 p) (hq : MemLp id 2 q) :
    planCost (p.prod q) ≠ ⊤ := by
  have h : MemLp (fun z : E×E => z.1-z.2) 2 (p.prod q) :=
    (hp.comp_fst q).sub (hq.comp_snd p)
  have hI : Integrable (fun z : E×E => halfQuadraticCost z.1 z.2) (p.prod q) :=
    (h.integrable_norm_pow' (p:=2)).div_const 2
  exact (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by unfold halfQuadraticCost; positivity)).mpr hI

private theorem cost_uniform_bound (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (t : ℝ) :
    primalHalfW2Sq (heatLaw p t) (heatLaw q t) ≤ planCost (p.prod q) := by
  let π := heatPlan (p.prod q) t
  have hx : π.fst = heatLaw p t := by
    have h := (heatPlan_marginals (p.prod q) t).1
    rwa [Measure.fst_prod] at h
  have hy : π.snd = heatLaw q t := by
    have h := (heatPlan_marginals (p.prod q) t).2
    rwa [Measure.snd_prod] at h
  have h : primalHalfW2Sq (heatLaw p t) (heatLaw q t) ≤ planCost π :=
    iInf_le (fun σ : {σ : Measure (E×E) // σ.fst = heatLaw p t ∧ σ.snd = heatLaw q t} =>
      planCost σ.1) ⟨π,hx,hy⟩
  exact h.trans_eq (heatPlan_cost (p.prod q) t)

/-- Countable choices plus common-noise lifting yield genuine, uniformly
additive-near-optimal couplings simultaneously for all nonnegative
variances. No donor Brenier theorem or abstract transport selector is used. -/
theorem exists_variance_near_optimal (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hp : MemLp id 2 p) (hq : MemLp id 2 q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Kernel ℝ (E×E), IsMarkovKernel K ∧ ∀ t ≥ 0,
      (K t).fst = heatLaw p t ∧ (K t).snd = heatLaw q t ∧
        planCost (K t) ≤ primalHalfW2Sq (heatLaw p t) (heatLaw q t) + ENNReal.ofReal ε := by
  classical
  let C := (planCost (p.prod q)).toReal
  let M := (gaussianSecond E).toReal
  let α := (ε/3)/(C+1)
  let δ := (ε/3)/(2*(1+α⁻¹)*(M+1))
  let opt := fun t => primalHalfW2Sq (heatLaw p t) (heatLaw q t)
  have hC₀ : 0 ≤ C := ENNReal.toReal_nonneg
  have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg
  have hα : 0 < α := by unfold α; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hC : ENNReal.ofReal C = planCost (p.prod q) :=
    ENNReal.ofReal_toReal (product_cost_finite p q hp hq)
  have hM : ENNReal.ofReal M = gaussianSecond E :=
    ENNReal.ofReal_toReal gaussianSecond_ne_top
  have hf (t : ℝ) : opt t ≠ ⊤ :=
    ne_top_of_le_ne_top (product_cost_finite p q hp hq) (cost_uniform_bound p q t)
  have hsel (n : ℕ) : ∃ π : ProbabilityMeasure (E×E),
      (π : Measure (E×E)).fst = heatLaw p (δ*n) ∧ (π : Measure (E×E)).snd = heatLaw q (δ*n) ∧
        planCost (π : Measure (E×E)) ≤ opt (δ*n)+ENNReal.ofReal (ε/3) := by
    have hlt : opt (δ*n) < opt (δ*n)+ENNReal.ofReal (ε/3) :=
      ENNReal.lt_add_right (hf _) (by positivity)
    conv_lhs at hlt => unfold opt primalHalfW2Sq
    obtain ⟨γ,hγ⟩ := iInf_lt_iff.mp hlt
    have hg : IsProbabilityMeasure γ.1 := by
      let : IsProbabilityMeasure (heatLaw p (δ*n)) := isProbabilityMeasure_heatLaw p (δ*n)
      exact ⟨by rw [← Measure.fst_univ,γ.2.1,measure_univ]⟩
    exact ⟨⟨γ.1,hg⟩,γ.2.1,γ.2.2,hγ.le⟩
  choose π hπ using hsel
  let K := variancePlanKernel δ π
  refine ⟨K,inferInstanceAs (IsMarkovKernel (variancePlanKernel δ π)),?_⟩
  intro t ht
  let u := gridTime δ t
  have hu := gridTime_bounds hδ ht
  have hs := variancePlanKernel_spec p q hδ ht π (fun n => ⟨(hπ n).1,(hπ n).2.1⟩)
  refine ⟨hs.1,hs.2.1,?_⟩
  change planCost (variancePlanKernel δ π t) ≤ opt t + ENNReal.ofReal ε
  rw [hs.2.2]
  have hGrid := (hπ (gridIndex δ t)).2.2
  change planCost (π (gridIndex δ t) : Measure (E×E)) ≤ opt u + _ at hGrid
  have hMod := backward_transport_cost_le p q hu.1 (sub_nonneg.mpr hu.2.1) hα
  rw [add_sub_cancel] at hMod
  change opt u ≤ ENNReal.ofReal (1+α)*opt t +
    ENNReal.ofReal (2*(1+α⁻¹)*(t-u))*gaussianSecond E at hMod
  have hα₁ : α*C ≤ ε/3 := by
    have H : α*(C+1) = ε/3 := by unfold α; field_simp [(by positivity : 0 < C+1).ne']
    linarith only [H,hα.le]
  have hδ₁ : 2*(1+α⁻¹)*δ*M ≤ ε/3 := by
    have H : 2*(1+α⁻¹)*δ*(M+1) = ε/3 := by
      unfold δ
      field_simp [(by positivity : 0 < 1+α⁻¹).ne',(by positivity : 0 < M+1).ne']
    have H' : 0 ≤ 2*(1+α⁻¹)*δ := by positivity
    linarith only [H,H']
  have hε₁ : ENNReal.ofReal α * opt t ≤ ENNReal.ofReal (ε/3) := by
    calc
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal C := by
        rw [hC]
        exact mul_le_mul_of_nonneg_left (cost_uniform_bound p q t) bot_le
      _ = ENNReal.ofReal (α*C) := by rw [ENNReal.ofReal_mul hα.le]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hα₁
  have hε₂ : ENNReal.ofReal (2*(1+α⁻¹)*(t-u))*gaussianSecond E ≤ ENNReal.ofReal (ε/3) := by
    have htu : 0 ≤ t-u := sub_nonneg.mpr hu.2.1
    rw [← hM,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(1+α⁻¹)*(t-u))]
    apply ENNReal.ofReal_le_ofReal
    have H := mul_le_mul_of_nonneg_right (le_of_lt hu.2.2) (show 0 ≤ 2*(1+α⁻¹)*M by positivity)
    nlinarith only [H,hδ₁]
  have hMod' : opt u ≤ opt t + ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3) := by
    apply hMod.trans
    rw [ENNReal.ofReal_add zero_le_one hα.le,add_mul,ENNReal.ofReal_one,one_mul]
    exact add_le_add (add_le_add_right hε₁ _) hε₂
  apply hGrid.trans
  apply (add_le_add_left hMod' _).trans_eq
  rw [add_assoc,add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

/-- The measurable selector may equivalently sample the moved coordinate
from a single kernel given variance and the true source coordinate. -/
theorem exists_variance_near_optimal_disintegrated (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hp : MemLp id 2 p) (hq : MemLp id 2 q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Kernel ℝ (E×E)) (C : Kernel (ℝ×E) E),
      IsMarkovKernel K ∧ IsMarkovKernel C ∧
        ∀ t ≥ 0,
          (K t).fst = heatLaw p t ∧ (K t).snd = heatLaw q t ∧
          (heatLaw p t) ⊗ₘ C.comap (fun x : E => (t,x)) measurable_prodMk_left = K t ∧
          planCost (K t) ≤ primalHalfW2Sq (heatLaw p t) (heatLaw q t) + ENNReal.ofReal ε := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K,hK,hs⟩ := exists_variance_near_optimal p q hp hq hε
  let : IsMarkovKernel K := hK
  let C := K.condKernel
  refine ⟨K,C,hK,inferInstance,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hs t ht
  refine ⟨h₁,h₂,?_,h₃⟩
  rw [← h₁]
  apply Measure.ext
  intro s hs'
  have H := congrArg (fun k : Kernel ℝ (E×E) => k t s) (Kernel.disintegrate K C)
  rw [Measure.compProd_apply hs',← H,Kernel.compProd_apply hs']
  rfl

end
end ColdStartV13.KineticVarianceSelector

#print axioms ColdStartV13.KineticVarianceSelector.backward_transport_cost_le
#print axioms ColdStartV13.KineticVarianceSelector.exists_variance_near_optimal
#print axioms ColdStartV13.KineticVarianceSelector.exists_variance_near_optimal_disintegrated
