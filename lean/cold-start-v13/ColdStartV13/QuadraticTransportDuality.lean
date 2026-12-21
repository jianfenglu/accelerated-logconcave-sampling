import ColdStartV13.CappedTransportExtension
import ColdStartV13.FiniteTransportDuality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Exact quadratic Kantorovich duality

Finite real-weight minimax, actual conditional matrix lifts, and bounded
continuous c-transforms prove duality first for each capped cost. The
uniform marginal second-moment tails then recover the unbounded cost.
-/
namespace ColdStartV13.QuadraticTransportDuality
open MeasureTheory Set
open ColdStartV13.QuadraticDualityBridge ColdStartV13.FiniteMeasureQuantization
open ColdStartV13.QuadraticFiniteLift ColdStartV13.FiniteTransportDuality
open ColdStartV13.CappedTransportExtension ColdStartV13.TransportFromLSI
open scoped ENNReal BoundedContinuousFunction BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [BorelSpace E] in
private theorem finite_fiber_sum (p : Measure E) [IsProbabilityMeasure p] {n : ℕ}
    {a : E → Fin n} (ha : Measurable a) : ∑ i, p.real (a ⁻¹' {i}) = 1 := by
  simpa using sum_measureReal_preimage_singleton (μ := p) Finset.univ (f := a)
    (fun i _ => ha (measurableSet_singleton i))

omit [NormedAddCommGroup E] [BorelSpace E] in
private theorem finite_weighted_integral (p : Measure E) [IsProbabilityMeasure p] {n : ℕ}
    {a : E → Fin n} (ha : Measurable a) (α : Fin n → ℝ) :
    ∫ x, α (a x) ∂p = ∑ i, p.real (a ⁻¹' {i}) * α i := by
  have : IsProbabilityMeasure (p.map a) := ⟨by rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hαm := (measurable_of_countable α).aestronglyMeasurable (μ := p.map a)
  have hα : Integrable α (p.map a) := Integrable.of_bound hαm (∑ i, ‖α i‖)
    (Filter.Eventually.of_forall fun i =>
      Finset.single_le_sum (fun j _ => norm_nonneg (α j)) (Finset.mem_univ i))
  rw [← integral_map ha.aemeasurable hαm, integral_fintype hα]
  simp only [measureReal_def, Measure.map_apply ha (measurableSet_singleton _), smul_eq_mul]

private theorem finite_integral_le_penalty (p : Measure E) [IsProbabilityMeasure p] {n : ℕ}
    {a : E → Fin n} (ha : Measurable a) (u : Fin n → E) (α : Fin n → ℝ)
    (g : E →ᵇ ℝ) (L : ℝ) (hg : ∀ i, α i ≤ g (u i))
    (hLip : ∀ x y, |g x-g y| ≤ L*‖x-y‖)
    (hE : Integrable (fun x => x-u (a x)) p) :
    (∑ i, p.real (a ⁻¹' {i}) * α i) ≤
      (∫ x, g x ∂p) + L*∫ x, ‖x-u (a x)‖ ∂p := by
  have hi : Integrable (fun x => α (a x)) p :=
    Integrable.of_bound ((measurable_of_countable α).comp ha).aestronglyMeasurable (∑ i, ‖α i‖)
      (Filter.Eventually.of_forall fun x =>
        Finset.single_le_sum (fun i _ => norm_nonneg (α i)) (Finset.mem_univ (a x)))
  have hj : Integrable g p := Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Filter.Eventually.of_forall g.norm_coe_le_norm)
  rw [← finite_weighted_integral p ha α, ← integral_const_mul L,
    ← integral_add hj (hE.norm.const_mul L)]
  refine integral_mono hi (hj.add (hE.norm.const_mul L)) fun x => ?_
  have hx := (neg_le_abs (g x-g (u (a x)))).trans (hLip x (u (a x)))
  change α (a x) ≤ g x + L * ‖x-u (a x)‖
  linarith only [hg (a x), hx]

private theorem capped_cost_matrix_cost (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [SecondCountableTopology E] (k : ℕ) {n m : ℕ}
    (a : E → Fin n) (b : E → Fin m) (ha : Measurable a) (hb : Measurable b)
    (u : Fin n → E) (v : Fin m → E) {A : Fin n × Fin m → ℝ}
    (hA : A ∈ RealPlans (fun i => p.real (a ⁻¹' {i})) (fun j => q.real (b ⁻¹' {j})))
    (he : Integrable (fun x => x-u (a x)) p) (hd : Integrable (fun y => y-v (b y)) q) :
    couplingCost (capQuadratic k) p q ≤
      ENNReal.ofReal (costFun (fun ij => capQuadratic k (u ij.1,v ij.2)) A) +
      ENNReal.ofReal ((2*Real.sqrt (k:ℝ)) *
        ((∫ x, ‖x-u (a x)‖ ∂p)+(∫ y, ‖y-v (b y)‖ ∂q))) := by
  have hR (i : Fin n) : ∑ j, ENNReal.ofReal (A (i,j)) = p (a ⁻¹' {i}) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hA.1 i j), hA.2.1 i]
    exact ENNReal.ofReal_toReal (by finiteness)
  have hC (j : Fin m) : ∑ i, ENNReal.ofReal (A (i,j)) = q (b ⁻¹' {j}) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hA.1 i j), hA.2.2 j]
    exact ENNReal.ofReal_toReal (by finiteness)
  have h := capCost_le_codeMatrix_add_L1_errors p q k a b ha hb u v (fun i j => ENNReal.ofReal (A (i,j))) hR hC
  have hcost (i : Fin n) (j : Fin m) : 0 ≤ capQuadratic k (u i,v j) :=
    le_min (quadratic_nonneg _) (by positivity)
  rw [← ofReal_integral_norm_eq_lintegral_enorm he, ← ofReal_integral_norm_eq_lintegral_enorm hd,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at h
  simp only [costFun, Fintype.sum_prod_type]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hcost i j) (hA.1 i j))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hcost _ j) (hA.1 _ j)),
    ENNReal.ofReal_mul (hcost _ _), mul_comm (ENNReal.ofReal (capQuadratic k (_, _)))]
  exact h

/-- Capped quadratic duality uses actual couplings and bounded continuous
potentials. Finite first moments suffice; no compactness of the laws, no
Prokhorov condition, and no dual attainment are needed. -/
theorem capped_quadratic_duality [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 1 p) (hq : MemLp (fun x : E => x) 1 q) (k : ℕ) :
    couplingCost (capQuadratic k) p q = boundedDualCost (capQuadratic k) p q := by
  classical
  let c : E × E → ℝ := capQuadratic k
  let L : ℝ := 2*Real.sqrt (k:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine le_antisymm ?_ (boundedDualCost_le_couplingCost c (capQuadratic_continuous k).measurable
    (fun z => le_min (quadratic_nonneg z) (by positivity)) p q)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let e : ℝ := ε
  have he : 0 < e := hε
  let η := e/(8*(L+1))
  have hη : 0 < η := div_pos he (by linarith only [hL])
  obtain ⟨n, a, u, ha, hEa⟩ := exists_measurable_finite_L1_quantizer p hp ((ENNReal.ofReal_pos.mpr hη).ne')
  obtain ⟨m, b, v, hb, hEb⟩ := exists_measurable_finite_L1_quantizer q hq ((ENNReal.ofReal_pos.mpr hη).ne')
  have haI : Integrable (fun x => x-u (a x)) p :=
    ⟨(measurable_id.sub ((measurable_of_countable u).comp ha)).aestronglyMeasurable,
      hEa.trans (by simp)⟩
  have hbI : Integrable (fun y => y-v (b y)) q :=
    ⟨(measurable_id.sub ((measurable_of_countable v).comp hb)).aestronglyMeasurable,
      hEb.trans (by simp)⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm haI, ENNReal.ofReal_lt_ofReal_iff hη] at hEa
  rw [← ofReal_integral_norm_eq_lintegral_enorm hbI, ENNReal.ofReal_lt_ofReal_iff hη] at hEb
  let R := L*((∫ x, ‖x-u (a x)‖ ∂p)+(∫ y, ‖y-v (b y)‖ ∂q))
  have hR0 : 0 ≤ R := mul_nonneg hL (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _))
  have hR : R ≤ e/4 := by
    calc R ≤ L*(η+η) := mul_le_mul_of_nonneg_left (add_le_add hEa.le hEb.le) hL
      _ ≤ (L+1)*(η+η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = e/4 := by
        dsimp [η]
        field_simp
        ring
  let μ (i : Fin n) := p.real (a ⁻¹' {i})
  let ν (j : Fin m) := q.real (b ⁻¹' {j})
  let C (i : Fin n × Fin m) := c (u i.1,v i.2)
  obtain ⟨A,hA,-,happ⟩ := exists_optimal_and_approximateDual C
    (μ := μ) (ν := ν) (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (finite_fiber_sum p ha) (finite_fiber_sum q hb)
  obtain ⟨α,β,hfeas,hnear⟩ := happ (e/2) (by positivity)
  have : Nonempty (Fin n) := ⟨a 0⟩
  obtain ⟨g,f,hfeas',hg,hf,hgL,hfL⟩ := exists_continuous_extension k u v α β hfeas
  have hα := finite_integral_le_penalty p ha u α g L hg hgL haI
  have hβ := finite_integral_le_penalty q hb v β f L hf hfL hbI
  let O := (∫ x, g x ∂p) + ∫ y, f y ∂q
  have hO : ENNReal.ofReal O ≤ boundedDualCost c p q := by
    have key : ∀ x y, g x - (-f) y ≤ c (x,y) := fun x y => by simpa using hfeas' x y
    refine (le_of_eq ?_).trans (le_iSup (fun a :
      {a : (E →ᵇ ℝ) × (E →ᵇ ℝ) // ∀ x y, a.2 x - a.1 y ≤ c (x,y)} =>
      ENNReal.ofReal ((∫ x, a.1.2 x ∂p) - ∫ y, a.1.1 y ∂q)) ⟨(-f,g),key⟩)
    simp [O, integral_neg]
  have hc : costFun C A ≤ O + (e/2+R) := by
    dsimp [dualValue, μ, ν] at hnear
    dsimp [O,R]
    linarith only [hα,hβ,hnear, mul_add L (∫ x, ‖x-u (a x)‖ ∂p) (∫ y, ‖y-v (b y)‖ ∂q)]
  have hcost : couplingCost c p q ≤ ENNReal.ofReal (costFun C A) + ENNReal.ofReal R :=
    capped_cost_matrix_cost p q k a b ha hb u v hA haI hbI
  calc couplingCost c p q
      ≤ ENNReal.ofReal (costFun C A) + ENNReal.ofReal R := hcost
    _ ≤ (ENNReal.ofReal O + ENNReal.ofReal (e/2+R)) + ENNReal.ofReal R :=
      add_le_add ((ENNReal.ofReal_le_ofReal hc).trans ENNReal.ofReal_add_le) le_rfl
    _ ≤ boundedDualCost c p q + ENNReal.ofReal e := by
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity : 0 ≤ e/2+R) hR0]
      exact add_le_add hO (ENNReal.ofReal_le_ofReal (by linarith only [hR]))
    _ = boundedDualCost c p q + ε := by simp [e]

/-- Exact quadratic Kantorovich duality for finite-second-moment probability
laws, including the finite-dimensional Euclidean laws in v13. -/
theorem quadratic_Kantorovich_duality [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q) :
    primalHalfW2Sq p q = dualHalfW2Sq p q :=
  quadratic_duality_of_capped p q hp hq fun k =>
    (capped_quadratic_duality p q (hp.mono_exponent (by norm_num)) (hq.mono_exponent (by norm_num)) k).le

end
end ColdStartV13.QuadraticTransportDuality
