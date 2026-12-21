import ColdStartV13.TransportFromLSI
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quadratic primal/dual transport: exact truncation bridge

These are the actual coupling measures and bounded-continuous potential
pairs used by the transport-from-LSI module. Weak duality is unconditional.
For finite second moments the unbounded primal is the increasing supremum
of the capped costs, with an explicit uniform error consisting of the two
marginal second-moment tails. No tightness/existence of an optimizer is
needed for this bridge.
-/

namespace ColdStartV13.QuadraticDualityBridge

open MeasureTheory ProbabilityTheory Filter Set Topology
open ColdStartV13.TransportFromLSI
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

abbrev Couplings (p q : Measure E) := {π : Measure (E × E) // π.fst = p ∧ π.snd = q}

def couplingCost (c : E × E → ℝ) (p q : Measure E) : ℝ≥0∞ :=
  ⨅ π : Couplings p q, ∫⁻ z, ENNReal.ofReal (c z) ∂π.1

def boundedDualCost (c : E × E → ℝ) (p q : Measure E) : ℝ≥0∞ :=
  ⨆ (a : {a : (E →ᵇ ℝ) × (E →ᵇ ℝ) // ∀ x y, a.2 x - a.1 y ≤ c (x,y)}),
    ENNReal.ofReal ((∫ x, a.1.2 x ∂p) - ∫ y, a.1.1 y ∂q)

def quadratic (z : E × E) : ℝ := halfQuadraticCost z.1 z.2

def capQuadratic (n : ℕ) (z : E × E) : ℝ := min (quadratic z) (2*(n:ℝ))

def tail (p : Measure E) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (max (‖x‖^2-(n:ℝ)) 0) ∂p

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_continuous : Continuous (quadratic : E × E → ℝ) := by
  unfold quadratic halfQuadraticCost
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem capQuadratic_continuous (n : ℕ) : Continuous (capQuadratic n : E × E → ℝ) :=
  quadratic_continuous.min continuous_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_nonneg (z : E × E) : 0 ≤ quadratic z := by
  unfold quadratic halfQuadraticCost
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_le_normSquares (z : E × E) : quadratic z ≤ ‖z.1‖^2 + ‖z.2‖^2 := by
  unfold quadratic halfQuadraticCost
  have hd : ‖z.1-z.2‖ ≤ ‖z.1‖+‖z.2‖ := norm_sub_le _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  nlinarith only [hs, sq_nonneg (‖z.1‖-‖z.2‖)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem quadratic_le_cap_add_tails (n : ℕ) (z : E × E) :
    quadratic z ≤ capQuadratic n z +
      (max (‖z.1‖^2-(n:ℝ)) 0 + max (‖z.2‖^2-(n:ℝ)) 0) := by
  unfold capQuadratic
  rcases le_or_gt (quadratic z) (2*(n:ℝ)) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h.le]
    linarith only [quadratic_le_normSquares z, le_max_left (‖z.1‖^2-(n:ℝ)) 0,
      le_max_left (‖z.2‖^2-(n:ℝ)) 0]

omit [BorelSpace E] in
theorem couplingCost_quadratic (p q : Measure E) :
    couplingCost quadratic p q = primalHalfW2Sq p q := rfl

omit [BorelSpace E] in
theorem boundedDualCost_quadratic (p q : Measure E) :
    boundedDualCost quadratic p q = dualHalfW2Sq p q := rfl

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem couplingCost_mono {c d : E × E → ℝ} (h : c ≤ d) (p q : Measure E) :
    couplingCost c p q ≤ couplingCost d p q :=
  iInf_mono fun _ => lintegral_mono fun z => ENNReal.ofReal_le_ofReal (h z)

omit [BorelSpace E] in
theorem boundedDualCost_mono {c d : E × E → ℝ} (h : c ≤ d) (p q : Measure E) :
    boundedDualCost c p q ≤ boundedDualCost d p q := by
  refine iSup_le fun a => ?_
  exact le_iSup_of_le ⟨a.1, fun x y => (a.2 x y).trans (h (x,y))⟩ le_rfl

/-- Bounded-continuous quadratic weak duality from the actual two marginals. -/
theorem boundedDualCost_le_couplingCost (c : E × E → ℝ) (hc : Measurable c)
    (hc0 : ∀ z, 0 ≤ c z) (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    boundedDualCost c p q ≤ couplingCost c p q := by
  refine iSup_le fun a => le_iInf fun ⟨π,hgM,hfM⟩ => ?_
  let f := a.1.1
  let g := a.1.2
  have hf : Integrable f q := Integrable.of_bound f.continuous.aestronglyMeasurable _
    (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hg : Integrable g p := Integrable.of_bound g.continuous.aestronglyMeasurable _
    (Filter.Eventually.of_forall g.norm_coe_le_norm)
  change π.map Prod.snd = q at hfM
  change π.map Prod.fst = p at hgM
  have hfπ : Integrable (fun z : E × E => f z.2) π :=
    hfM.symm ▸ hf |>.comp_measurable measurable_snd
  have hgπ : Integrable (fun z : E × E => g z.1) π :=
    hgM.symm ▸ hg |>.comp_measurable measurable_fst
  by_cases htop : (∫⁻ z, ENNReal.ofReal (c z) ∂π) = ∞
  · rw [htop]
    exact le_top
  have hi : Integrable c π := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hc0)).mpr (lt_top_iff_ne_top.mpr htop)⟩
  change ENNReal.ofReal ((∫ x, g x ∂p) - ∫ y, f y ∂q) ≤ ∫⁻ z, ENNReal.ofReal (c z) ∂π
  rw [← hgM, ← hfM, integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_sub hgπ hfπ, ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hc0)]
  exact ENNReal.ofReal_le_ofReal (integral_mono (hgπ.sub hfπ) hi (fun z => a.2 z.1 z.2))

theorem dualHalfW2Sq_le_primalHalfW2Sq [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    dualHalfW2Sq p q ≤ primalHalfW2Sq p q :=
  boundedDualCost_le_couplingCost quadratic quadratic_continuous.measurable quadratic_nonneg p q

/-- A single cap loses no more than the two marginal moment tails, uniformly
over all feasible couplings. -/
theorem primalHalfW2Sq_le_capCost_add_tails [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (n : ℕ) :
    primalHalfW2Sq p q ≤ couplingCost (capQuadratic n) p q + (tail p n + tail q n) := by
  let : Nonempty (Couplings p q) := ⟨⟨p.prod q, by simp, by simp⟩⟩
  have ht : Measurable (fun x : E => ENNReal.ofReal (max (‖x‖^2-(n:ℝ)) 0)) := by fun_prop
  have hc : Measurable (fun z : E × E => ENNReal.ofReal (capQuadratic n z)) :=
    (capQuadratic_continuous n).measurable.ennreal_ofReal
  rw [couplingCost, ENNReal.iInf_add]
  refine le_iInf fun ⟨π,hpM,hqM⟩ => ?_
  change π.map Prod.fst = p at hpM
  change π.map Prod.snd = q at hqM
  refine (iInf_le (fun π : Couplings p q => ∫⁻ z, ENNReal.ofReal (quadratic z) ∂π.1)
    ⟨π,hpM,hqM⟩).trans ?_
  change (∫⁻ z, ENNReal.ofReal (quadratic z) ∂π) ≤
    (∫⁻ z, ENNReal.ofReal (capQuadratic n z) ∂π) + (tail p n+tail q n)
  rw [tail, tail, ← hpM, ← hqM, lintegral_map ht measurable_fst, lintegral_map ht measurable_snd,
    ← lintegral_add_left (f:=fun z : E × E => ENNReal.ofReal (max (‖z.1‖^2-(n:ℝ)) 0)) (ht.comp measurable_fst), ← lintegral_add_left hc]
  apply lintegral_mono
  intro z
  dsimp only
  have hcap : 0 ≤ capQuadratic n z := le_min (quadratic_nonneg z) (by positivity)
  rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
    ← ENNReal.ofReal_add hcap (by positivity)]
  exact ENNReal.ofReal_le_ofReal (quadratic_le_cap_add_tails n z)

/-- Finite second moment is enough for the *actual* marginal tail error to
vanish. No finite-support, bounded density, or higher moment is needed. -/
theorem tail_tendsto_zero (p : Measure E) (h2 : MemLp (fun x : E => x) 2 p) :
    Tendsto (tail p) atTop (𝓝 0) := by
  have hi : Integrable (fun x : E => ‖x‖^2) p :=
    (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have hm (n : ℕ) : Integrable (fun x : E => max (‖x‖^2-(n:ℝ)) 0) p := by
    refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg n)) (sq_nonneg _)
  have ht : Tendsto (fun n : ℕ => ∫ x : E, max (‖x‖^2-(n:ℝ)) 0 ∂p) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=p)
      (F:=fun n : ℕ => fun x : E => max (‖x‖^2-(n:ℝ)) 0) (f:=fun _=>0)
      (fun x => ‖x‖^2) (fun n => (hm n).aestronglyMeasurable) hi
      (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (Nat.cast_nonneg n)) (sq_nonneg _))
      (Filter.Eventually.of_forall fun x => by
        obtain ⟨n, hn⟩ := exists_nat_ge (‖x‖^2)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk => ?_)
        change 0 = max (‖x‖^2-(k:ℝ)) 0
        rw [max_eq_right (sub_nonpos.mpr (hn.trans (by exact_mod_cast hk)))] )
    simpa only [integral_zero] using h
  have he (n : ℕ) : tail p n = ENNReal.ofReal (∫ x : E, max (‖x‖^2-(n:ℝ)) 0 ∂p) :=
    (ofReal_integral_eq_lintegral_ofReal (hm n) (Filter.Eventually.of_forall fun _ => le_max_right _ _)).symm
  have he' := funext he
  rw [he']
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp ht

/-- Exchange the supremum over the bounded caps and the coupling infimum for
the unbounded quadratic cost, by the uniform controlled marginal tails. -/
theorem primalHalfW2Sq_eq_iSup_capCost [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q) :
    primalHalfW2Sq p q = ⨆ n : ℕ, couplingCost (capQuadratic n) p q := by
  apply le_antisymm
  · let M := ⨆ n : ℕ, couplingCost (capQuadratic n) p q
    have hM : Tendsto (fun n : ℕ => M + (tail p n + tail q n)) atTop (𝓝 M) := by
      simpa only [add_zero] using ((tail_tendsto_zero p hp).add (tail_tendsto_zero q hq)).const_add M
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hM (Filter.Eventually.of_forall fun n =>
      (primalHalfW2Sq_le_capCost_add_tails p q n).trans
        (add_le_add_left (le_iSup (fun n => couplingCost (capQuadratic n) p q) n) _))
  · exact iSup_le fun n => couplingCost_mono (fun _ => min_le_left _ _) p q

/-- The strictly smaller remaining dual problem is for bounded continuous
capped costs; the unbounded quadratic limit, its measures, second moments,
and the dual embedding are all discharged. -/
theorem quadratic_duality_of_capped [SecondCountableTopology E] (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hp : MemLp (fun x : E => x) 2 p) (hq : MemLp (fun x : E => x) 2 q)
    (hC : ∀ n : ℕ, couplingCost (capQuadratic n) p q ≤ boundedDualCost (capQuadratic n) p q) :
    primalHalfW2Sq p q = dualHalfW2Sq p q := by
  refine le_antisymm ?_ (dualHalfW2Sq_le_primalHalfW2Sq p q)
  rw [primalHalfW2Sq_eq_iSup_capCost p q hp hq]
  exact iSup_le fun n => (hC n).trans (boundedDualCost_mono (fun _ => min_le_left _ _) p q)

end
end ColdStartV13.QuadraticDualityBridge
