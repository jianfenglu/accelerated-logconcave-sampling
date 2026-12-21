import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.ClockScheduledTableAddresses
import ColdStartV13.HeatEndpoint
import ColdStartV13.PosteriorMoments

namespace ColdStartV13.VisitMeanForceZeroGainReferenceLaws
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Every real Fejér root and its physical descendants have open
variance, including every prefix used by the exact chronological law. -/
theorem radius_open (C : Data d) (i : Root C.p) (l : List (Clock C.p)) :
    0<radius C.q i.val l ∧ radius C.q i.val l<1 := by
  have hR := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  refine ⟨hR.1,?_⟩
  let t := Quadrature.node ((2^C.p)^2) i.val/2
  have hT : 0<t := (by positivity : 0<(1:ℝ)/(2*((2^C.p:ℝ)^2)^2)).trans_le
    (root_time_floor C.p i.property)
  have hT₁ : t≤1/2 := by
    have h := (QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val).2
    change Quadrature.node ((2^C.p)^2) i.val/2≤1/2
    linarith
  have hRoot : rootRadius C.p i.val<1 := by
    change Real.sqrt (1-t^2)<1
    have h' : 0≤1-t^2 := by nlinarith only [hT,hT₁,mul_nonneg hT.le (sub_nonneg.mpr hT₁)]
    by_contra! hn
    have hn₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hn 2
    rw [Real.sq_sqrt h'] at hn₂
    nlinarith only [hn₂,sq_pos_of_pos hT]
  have hPow : (C.q^2)^l.length≤1 := pow_le_one₀ (sq_nonneg _) (C.frame.q_ceil.trans (by norm_num))
  exact (mul_le_of_le_one_right (rootRadius_bounds C.p i.val).1.le hPow).trans_lt hRoot

/-- The exact original radius-dependent reference posterior λ_i. -/
def reference (C : Data d) (i : Root C.p) (l : List (Clock C.p)) (x : E) : Measure E :=
  let r := radius C.q i.val l
  let ρ := gibbs (scaledPotential C.U C.a)
  HeatEquation.posterior (heatLaw ρ (r^2)) (1-r^2) x

/-- The actual reference λ_i is a probability with a finite second
moment for every fixed X by the true positive-width Gaussian posterior,
without assuming any extra reference prior moment. -/
theorem reference_moment (C : Data d) (i : Root C.p) (l : List (Clock C.p)) (x : E) :
    IsProbabilityMeasure (reference C i l x) ∧ MemLp id 2 (reference C i l x) := by
  let r := radius C.q i.val l
  let ρ := gibbs (scaledPotential C.U C.a)
  let p := heatLaw ρ (r^2)
  have hR : 0<r ∧ r<1 := radius_open C i l
  have hv : 0<1-r^2 := by nlinarith only [hR.1,hR.2,mul_pos hR.1 (sub_pos.mpr hR.2)]
  let _ : IsProbabilityMeasure ρ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  let _ : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ (r^2)
  have hP : reference C i l x=GaussianConvolution.posterior p (Real.sqrt (1-r^2)) x := by
    change HeatEquation.posterior p (1-r^2) x=GaussianConvolution.posterior p (Real.sqrt (1-r^2)) x
    unfold GaussianConvolution.posterior HeatEquation.posterior
    rw [show (Real.sqrt (1-r^2))^2=1-r^2 from Real.sq_sqrt hv.le]
  rw [hP]
  exact PosteriorMoments.position_memLp p (Real.sqrt_pos.mpr hv) x

instance reference_probability (C : Data d) (i : Root C.p) (l : List (Clock C.p)) (x : E) :
    IsProbabilityMeasure (reference C i l x) := (reference_moment C i l x).1
end
end ColdStartV13.VisitMeanForceZeroGainReferenceLaws
#print axioms ColdStartV13.VisitMeanForceZeroGainReferenceLaws.radius_open
#print axioms ColdStartV13.VisitMeanForceZeroGainReferenceLaws.reference_moment
