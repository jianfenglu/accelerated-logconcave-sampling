import ColdStartV13.StandardAxiomAudit
import ColdStartV13.FisherHeatConsequences
import ColdStartV13.HeatLawSemigroup
import ColdStartV13.Reuse.TauCeti.ConditionalKL
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Additional position heat costs at most time times the initial Fisher

This is the positive-time upper entropy drop used for Z=X₊+√uG₂ in v13.
It is stated for actual previously smoothed marginals; the finite fourth
moment premise is the one used by the checked Fisher evolution argument.
-/
namespace ColdStartV13.KineticExtraHeat
open Filter Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatLawSemigroup
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatEvolution ColdStartV13.FisherHeatConsequences
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- If the prior reference is strongly log-concave, the marginal
position Fisher decreases over further heat; hence the entropy drop from
r to r+u is bounded by u/2 times the actual initial position Fisher. -/
theorem extra_heat_entropy_le (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (id : E→E) 4 p) {U : E→ℝ} {m L r u : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hr : 0 < r) (hu : 0 ≤ u)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hq : MemLp (id : E→E) 2 (gibbs U)) :
    let P := heatLaw p r
    let Q := heatLaw (gibbs U) r
    (klDiv P Q).toReal-(klDiv (heatLaw P u) (heatLaw Q u)).toReal ≤
      u/2*relativeFisher p (gibbs U) r := by
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hIU
  let : IsProbabilityMeasure (heatLaw p r) := isProbabilityMeasure_heatLaw p r
  let : IsProbabilityMeasure (heatLaw q r) := isProbabilityMeasure_heatLaw q r
  let D := fun t => (klDiv (heatLaw p t) (heatLaw q t)).toReal
  let I := relativeFisher p q
  have hI0 : ∀ t, 0 ≤ I t := fun _ => integral_nonneg (fun _ => sq_nonneg _)
  have hdI (t : ℝ) (ht : 0 < t) : ∃ d, HasDerivAt I d t ∧
      d ≤ -(2*m)*I t/(1+m*t) :=
    gaussian_relativeFisher_gibbs_differential (stdOrthonormalBasis ℝ E) p hp hm hmL ht hsc hd hLip hIU
  have hMon : AntitoneOn I (Set.Ioi (0:ℝ)) := by
    intro x hx y hy hxy
    have hpX : 0 < 1+m*x := by have := (show 0 < x from hx).le; positivity
    have hXY : 1+m*x ≤ 1+m*y := add_le_add_right (mul_le_mul_of_nonneg_left hxy hm.le) 1
    have hSq := pow_le_pow_left₀ hpX.le hXY 2
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hSq (hI0 y)).trans
      ((fisherClock_antitone hm.le hdI) hx hy hxy)) (sq_pos_of_pos hpX)
  let F := fun t => D t + t*(I r/2)
  have hF (t : ℝ) (ht : 0 < t) : HasDerivAt F (-(I t)/2+I r/2) t := by
    have h := (gaussian_relative_deBruijn_law p q (hp.mono_exponent (by norm_num)) hq ht).2
    exact h.add (by simpa using (hasDerivAt_id t).mul_const (I r/2))
  have hFM := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r (r+u))
    (fun x hx => (hF x (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hF x (hr.trans hx.1)).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      have h := hMon hr (hr.trans hx.1) hx.1.le
      linarith only [h])
  have hh := hFM (show r ∈ Icc r (r+u) from ⟨le_rfl,by linarith⟩)
    (show r+u ∈ Icc r (r+u) from ⟨by linarith,le_rfl⟩) (by linarith)
  dsimp only
  rw [heatLaw_add p hr.le hu,heatLaw_add q hr.le hu]
  change D r-D (r+u) ≤ u/2*I r
  dsimp only [F] at hh
  nlinarith only [hh]


/-- The entropy gap used in the first line after the current comparison.
The phase KL, the momentum conditional KL, and the additional position
heat KL are genuine divergences. A_s and its estimated joint Fisher
are externally supplied, since the theorem is useful at each length. -/
theorem physical_gap_of_positionFisher (Λ : Measure (E×E)) [IsProbabilityMeasure Λ]
    (p : Measure E) [IsProbabilityMeasure p] (hp : MemLp (id : E→E) 4 p)
    {U : E→ℝ} {m L r u A_s I_tilde : ℝ}
    (hm : 0 < m) (hmL : m ≤ L) (hr : 0 < r) (hu : 0 ≤ u)
    (hsc : StrongConvexOn Set.univ m U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ L*‖x-y‖)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hq : MemLp (id : E→E) 2 (gibbs U))
    (hPos : Λ.fst = heatLaw p r)
    (hFin : klDiv Λ ((heatLaw (gibbs U) r).prod (stdGaussian E)) ≠ ⊤)
    (hI : relativeFisher p (gibbs U) r ≤ I_tilde) :
    let μ := heatLaw (gibbs U) r
    let H := (klDiv Λ (μ.prod (stdGaussian E))).toReal
    let K := (klDiv Λ (Λ.fst.prod (stdGaussian E))).toReal
    let h := (klDiv (heatLaw Λ.fst u) (heatLaw μ u)).toReal
    A_s-h ≤ (A_s-H)+K+u/2*I_tilde := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hIU
  let μ := heatLaw q r
  let : IsProbabilityMeasure μ := isProbabilityMeasure_heatLaw q r
  let γ := stdGaussian E
  have hD := Λ.disintegrate Λ.condKernel
  have hEq : klDiv Λ (μ.prod γ) = klDiv Λ.fst μ + klDiv Λ (Λ.fst.prod γ) := by
    have h := klDiv_compProd_eq_add Λ.fst μ Λ.condKernel (Kernel.const E γ)
    rw [Measure.compProd_const,Measure.compProd_const,hD] at h
    exact h
  change klDiv Λ (μ.prod γ) ≠ ⊤ at hFin
  have hNT := ENNReal.add_ne_top.mp (hEq ▸ hFin)
  have hReal := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_add hNT.1 hNT.2] at hReal
  have h := extra_heat_entropy_le p hp hm hmL hr hu hsc hd hLip hIU hq
  have h' : (klDiv Λ.fst μ).toReal-(klDiv (heatLaw Λ.fst u) (heatLaw μ u)).toReal ≤ u/2*I_tilde := by
    rw [hPos]
    exact h.trans (mul_le_mul_of_nonneg_left hI (by positivity))
  change A_s-(klDiv (heatLaw Λ.fst u) (heatLaw μ u)).toReal ≤
    (A_s-(klDiv Λ (μ.prod γ)).toReal)+(klDiv Λ (Λ.fst.prod γ)).toReal+u/2*I_tilde
  linarith only [hReal,h']

end
end ColdStartV13.KineticExtraHeat

#print axioms ColdStartV13.KineticExtraHeat.extra_heat_entropy_le
#print axioms ColdStartV13.KineticExtraHeat.physical_gap_of_positionFisher

#assert_standard_axioms ColdStartV13.KineticExtraHeat.extra_heat_entropy_le
#assert_standard_axioms ColdStartV13.KineticExtraHeat.physical_gap_of_positionFisher
