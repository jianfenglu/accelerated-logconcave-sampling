import ColdStartV13.Reuse.TauCeti.EntropyDual
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Explicit Bobkov–Gentil–Ledoux reduction
Actual coupling cost, bounded-continuous transport dual tests, and exact
log-Sobolev/Hamilton–Jacobi coefficient. The spatial Hamilton–Jacobi
regularity and the transport duality are distinct input statements.
-/

namespace ColdStartV13.TransportFromLSI

open MeasureTheory InformationTheory Filter Set Topology ColdStartV13.TauCetiPort
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- Z is the exponential partition, A the integral of h Q_t f
against the unnormalized tilt, and I the spatial score energy against
that tilt. Differentiating Z uses Hamilton–Jacobi; the entropy–energy
bound is the scaled log-Sobolev step. -/
theorem log_partition_one_le_of_LSI_HJ {h k : ℝ} (Z A I : ℝ → ℝ)
    (hZ : ∀ t ∈ Ioo (0:ℝ) 1, 0 < Z t)
    (hD : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Z (A t - h*t*I t/2) t)
    (hLSI : ∀ t ∈ Ioo (0:ℝ) 1, t*A t - Z t*Real.log (Z t) ≤ h*t^2*I t/2)
    (hC : ContinuousOn (fun t : ℝ => if t = 0 then k else Real.log (Z t)/t) (Icc 0 1)) :
    Real.log (Z 1) ≤ k := by
  let P := fun t : ℝ => if t = 0 then k else Real.log (Z t)/t
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt P (((A t - h*t*I t/2)/Z t*t - Real.log (Z t)*1)/t^2) t := by
    have hd := ((hD t ht).log (hZ t ht).ne').div (hasDerivAt_id t) ht.1.ne'
    apply hd.congr_of_eventuallyEq
    exact Filter.mem_of_superset (Ioi_mem_nhds ht.1) (fun s hs => by
      have hpos : 0 < s := hs
      simp [P, hpos.ne'])
  have hs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : deriv P t ≤ 0 := by
    rw [(hd t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
    rw [sub_nonpos, mul_one, div_mul_eq_mul_div, div_le_iff₀ (hZ t ht)]
    linarith only [hLSI t ht,
      show (A t-h*t*I t/2)*t = t*A t - h*t^2*I t/2 by ring,
      show Real.log (Z t)*Z t = Z t*Real.log (Z t) by ring]
  have ha : AntitoneOn P (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hC
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · simpa only [interior_Icc] using hs
  simpa [P] using ha (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp)
    (show (0:ℝ) ≤ 1 by norm_num)

section Couplings
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def halfQuadraticCost (x y : E) : ℝ := ‖x-y‖^2/2

/-- Exactly half the W₂ squared cost, over actual marginals of measures. -/
def primalHalfW2Sq (p q : Measure E) : ℝ≥0∞ :=
  ⨅ (π : {π : Measure (E × E) // π.fst = p ∧ π.snd = q}),
    ∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π.1

def AdmissiblePair (f g : E →ᵇ ℝ) : Prop :=
  ∀ x y, g x - f y ≤ halfQuadraticCost x y

def dualHalfW2Sq (p q : Measure E) : ℝ≥0∞ :=
  ⨆ (a : {a : (E →ᵇ ℝ) × (E →ᵇ ℝ) // AdmissiblePair a.1 a.2}),
    ENNReal.ofReal ((∫ x, a.1.2 x ∂p) - ∫ y, a.1.1 y ∂q)

def hopfLaxOne (f : E →ᵇ ℝ) (x : E) : ℝ :=
  sInf (Set.range (fun y => f y + halfQuadraticCost x y))

omit [MeasurableSpace E] [BorelSpace E] in
theorem AdmissiblePair.le_hopfLaxOne {f g : E →ᵇ ℝ} (hfg : AdmissiblePair f g) (x : E) :
    g x ≤ hopfLaxOne f x := by
  unfold hopfLaxOne
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨y, rfl⟩
  linarith only [hfg x y]

private theorem integrable_exp_bounded_test (q : Measure E) [IsProbabilityMeasure q]
    (g : E →ᵇ ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Integrable (fun x => Real.exp (h*g x)) q :=
  .of_mem_Icc 0 (Real.exp (h*‖g‖)) (g.continuous.measurable.const_mul h).exp.aemeasurable
    (Filter.Eventually.of_forall fun x => ⟨(Real.exp_pos _).le,
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Real.le_norm_self _).trans (g.norm_coe_le_norm x)) hh)⟩)

/-- Gibbs variational duality converts the exponential bound into the
correct scaled entropy bound on bounded continuous transport tests. -/
theorem dualHalfW2Sq_mul_le_klDiv_of_exponential (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : ℝ} (hh : 0 < h)
    (hExp : ∀ f g : E →ᵇ ℝ, AdmissiblePair f g →
      ∫ x, Real.exp (h*g x) ∂q ≤ Real.exp (h*∫ y, f y ∂q)) :
    ENNReal.ofReal h * dualHalfW2Sq p q ≤ klDiv p q := by
  rw [dualHalfW2Sq, ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  let f := a.1.1
  let g := a.1.2
  have hgi : Integrable g p := Integrable.of_bound g.continuous.aestronglyMeasurable _
    (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hg := hgi.const_mul h
  have hge := integrable_exp_bounded_test q g hh.le
  have hlog : Real.log (∫ x, Real.exp (h*g x) ∂q) ≤ h*(∫ y, f y ∂q) := by
    rw [← Real.log_exp (h*∫ y, f y ∂q)]
    exact Real.log_le_log (integral_exp_pos hge) (hExp f g a.2)
  have hKL := ofReal_integral_sub_log_integral_exp_le_klDiv hg hge
  change ENNReal.ofReal h * ENNReal.ofReal ((∫ x, g x ∂p) - ∫ y, f y ∂q) ≤ _
  rw [← ENNReal.ofReal_mul hh.le]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hKL
  rw [integral_const_mul, mul_sub]
  linarith only [hlog]

/-- Conditional T₂ on actual coupling cost. The premise is the usual
Kantorovich primal-to-dual direction, not the entropy–transport result. -/
theorem primalHalfW2Sq_mul_le_klDiv_of_hopfLaxOne (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : ℝ} (hh : 0 < h)
    (hDual : primalHalfW2Sq p q ≤ dualHalfW2Sq p q)
    (hExp : ∀ f : E →ᵇ ℝ, Integrable (fun x => Real.exp (h*hopfLaxOne f x)) q ∧
      ∫ x, Real.exp (h*hopfLaxOne f x) ∂q ≤ Real.exp (h*∫ y, f y ∂q)) :
    ENNReal.ofReal h * primalHalfW2Sq p q ≤ klDiv p q := by
  have hd : ENNReal.ofReal h * primalHalfW2Sq p q ≤ ENNReal.ofReal h * dualHalfW2Sq p q := by gcongr
  refine hd.trans (dualHalfW2Sq_mul_le_klDiv_of_exponential p q hh ?_)
  intro f g ha
  exact (integral_mono (integrable_exp_bounded_test q g hh.le) (hExp f).1 (fun x =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ha.le_hopfLaxOne x) hh.le))).trans (hExp f).2

/-- The actual time-t quadratic Hopf–Lax expression (used only for t>0). -/
def hopfLaxAt (f : E →ᵇ ℝ) (t : ℝ) (x : E) : ℝ :=
  sInf (Set.range (fun y => f y + halfQuadraticCost x y/t))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hopfLaxAt_fiber_bddBelow (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    BddBelow (Set.range (fun y => f y + halfQuadraticCost x y/t)) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hf : -‖f‖ ≤ f y :=
    (neg_le_neg (f.norm_coe_le_norm y)).trans (by rw [Real.norm_eq_abs]; exact neg_abs_le _)
  exact hf.trans (le_add_of_nonneg_right (by unfold halfQuadraticCost; positivity))

omit [MeasurableSpace E] [BorelSpace E] in
theorem hopfLaxAt_upperSemicontinuous (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) :
    UpperSemicontinuous (hopfLaxAt f t) := by
  change UpperSemicontinuous (fun x => ⨅ y, f y + halfQuadraticCost x y/t)
  exact upperSemicontinuous_ciInf (hopfLaxAt_fiber_bddBelow f ht) (fun y =>
    (show Continuous (fun x => f y + halfQuadraticCost x y/t) by
      unfold halfQuadraticCost
      fun_prop).upperSemicontinuous)

omit [MeasurableSpace E] [BorelSpace E] in
theorem hopfLaxAt_le_self (f : E →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : E) :
    hopfLaxAt f t x ≤ f x := by
  have hb := csInf_le (hopfLaxAt_fiber_bddBelow f ht x)
    (Set.mem_range_self x)
  simpa [hopfLaxAt, halfQuadraticCost] using hb

omit [MeasurableSpace E] [BorelSpace E] in
theorem hopfLaxAt_one (f : E →ᵇ ℝ) : hopfLaxAt f 1 = hopfLaxOne f := by
  funext x
  simp only [hopfLaxAt, hopfLaxOne, div_one]

def hopfLaxPartition (q : Measure E) (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (h*t*hopfLaxAt f t x) ∂q

def hopfLaxWeightedPotential (q : Measure E) (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x, h*hopfLaxAt f t x * Real.exp (h*t*hopfLaxAt f t x) ∂q

section
variable [NormedSpace ℝ E]

def hopfLaxWeightedEnergy (q : Measure E) (h : ℝ) (f : E →ᵇ ℝ) (t : ℝ) : ℝ :=
  ∫ x, ‖fderiv ℝ (hopfLaxAt f t) x‖^2 * Real.exp (h*t*hopfLaxAt f t x) ∂q

omit [NormedSpace ℝ E] in
private theorem hopfLaxExp_integrable (q : Measure E) [IsProbabilityMeasure q]
    (f : E →ᵇ ℝ) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) :
    Integrable (fun x => Real.exp (h*t*hopfLaxAt f t x)) q :=
  .of_mem_Icc 0 (Real.exp (h*t*‖f‖))
    ((hopfLaxAt_upperSemicontinuous f ht).measurable.const_mul _).exp.aemeasurable
    (Filter.Eventually.of_forall fun x => ⟨(Real.exp_pos _).le,
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((hopfLaxAt_le_self f ht x).trans ((Real.le_norm_self _).trans (f.norm_coe_le_norm x)))
        (mul_nonneg hh ht.le))⟩)

/-- The unproved analytic premises, now phrased using the actual integrated
Hopf–Lax potential, partition and Fisher integrand rather than formal symbols. -/
structure HopfLaxEvolution (q : Measure E) (h : ℝ) (f : E →ᵇ ℝ) : Prop where
  time_derivative : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (hopfLaxPartition q h f)
    (hopfLaxWeightedPotential q h f t - h*t*hopfLaxWeightedEnergy q h f t/2) t
  entropy_energy : ∀ t ∈ Ioo (0:ℝ) 1,
    t*hopfLaxWeightedPotential q h f t -
      hopfLaxPartition q h f t * Real.log (hopfLaxPartition q h f t) ≤
        h*t^2*hopfLaxWeightedEnergy q h f t/2
  continuous_at_endpoints : ContinuousOn
    (fun t : ℝ => if t = 0 then h*(∫ x, f x ∂q) else Real.log (hopfLaxPartition q h f t)/t)
    (Icc 0 1)

/-- The exact time-Hamilton–Jacobi, entropy/Fisher and endpoint statements
imply the infimal-convolution exponential bound, with genuine integrability. -/
theorem hopfLaxOne_exp_le_of_evolution (q : Measure E) [IsProbabilityMeasure q] {h : ℝ}
    (hh : 0 < h) (f : E →ᵇ ℝ) (he : HopfLaxEvolution q h f) :
    Integrable (fun x => Real.exp (h*hopfLaxOne f x)) q ∧
      ∫ x, Real.exp (h*hopfLaxOne f x) ∂q ≤ Real.exp (h*∫ y, f y ∂q) := by
  have hI : Integrable (fun x => Real.exp (h*hopfLaxOne f x)) q := by
    simpa only [mul_one, hopfLaxAt_one] using hopfLaxExp_integrable q f hh.le one_pos
  refine ⟨hI, ?_⟩
  have hZ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < hopfLaxPartition q h f t :=
    integral_exp_pos (hopfLaxExp_integrable q f hh.le ht.1)
  have hlog := log_partition_one_le_of_LSI_HJ
    (hopfLaxPartition q h f) (hopfLaxWeightedPotential q h f) (hopfLaxWeightedEnergy q h f)
    hZ he.time_derivative he.entropy_energy he.continuous_at_endpoints
  have hZ1 : 0 < hopfLaxPartition q h f 1 := integral_exp_pos
    (hopfLaxExp_integrable q f hh.le one_pos)
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hZ1] at h
  simpa only [hopfLaxPartition, mul_one, hopfLaxAt_one] using h

/-- BGL transport/entropy reduction for the actual half-W₂ cost, with the
geometry and the original sharp constant explicit. -/
theorem primalHalfW2Sq_mul_le_klDiv_of_evolution (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : ℝ} (hh : 0 < h)
    (hDual : primalHalfW2Sq p q ≤ dualHalfW2Sq p q)
    (he : ∀ f : E →ᵇ ℝ, HopfLaxEvolution q h f) :
    ENNReal.ofReal h * primalHalfW2Sq p q ≤ klDiv p q :=
  primalHalfW2Sq_mul_le_klDiv_of_hopfLaxOne p q hh hDual
    (fun f => hopfLaxOne_exp_le_of_evolution q hh f (he f))

end

end Couplings
end
end ColdStartV13.TransportFromLSI
