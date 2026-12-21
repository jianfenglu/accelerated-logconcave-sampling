import ColdStartV13.KineticSmoothedTransport
import ColdStartV13.KineticVariancePlan

/-! The near-optimal, randomized form of the kinetic T₂ cost bound. -/
namespace ColdStartV13.KineticRandomCost
open Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.GibbsCurvature ColdStartV13.GibbsTransportAllLaws
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.KineticVariancePlan
open ColdStartV13.KineticSmoothedTransport
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Additive tolerance ε in the half quadratic cost contributes exactly mε
to the entropy-valued cost on the right. -/
theorem smoothed_near_optimal_displacement_cost [Nontrivial E] (p : Measure E)
    [IsProbabilityMeasure p]
    {U : E→ℝ} {m : ℝ} (hm : 0 < m) (hU : Continuous U)
    (hsc : StrongConvexOn Set.univ m U)
    (hIQ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hFin : klDiv p (gibbs U) ≠ ⊤)
    (v : ℝ) (π : Measure (E×E)) {ε : ℝ} (hε : 0 ≤ ε)
    (hcost : planCost π ≤
      primalHalfW2Sq (heatLaw p v) (heatLaw (gibbs U) v) + ENNReal.ofReal ε) :
    MemLp (fun z : E×E => z.1-z.2) 2 π ∧
      (∫ z : E×E, ‖z.1-z.2‖^2 ∂π) ≤
        2*((klDiv p (gibbs U)).toReal+m*ε)/m := by
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hIQ
  let f := fun z : E×E => halfQuadraticCost z.1 z.2
  have hfM : Measurable f := by unfold f halfQuadraticCost; fun_prop
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f halfQuadraticCost; positivity
  have hW := heat_transport_contraction p q v
  have hT2 := gibbs_quadraticTransport_all p hm hU hsc
  have hR : klDiv p q + ENNReal.ofReal (m*ε) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hFin,ENNReal.ofReal_ne_top⟩
  have hBound : ENNReal.ofReal m * planCost π ≤ klDiv p q + ENNReal.ofReal (m*ε) := by
    apply (mul_le_mul_of_nonneg_left hcost bot_le).trans
    rw [mul_add,← ENNReal.ofReal_mul hm.le]
    exact add_le_add ((mul_le_mul_of_nonneg_left hW bot_le).trans hT2) le_rfl
  have hFinI : (∫⁻ z, ENNReal.ofReal (f z) ∂π) ≠ ⊤ := by
    intro h
    change planCost π = ⊤ at h
    rw [h,ENNReal.mul_top (by positivity : ENNReal.ofReal m ≠ 0)] at hBound
    exact hR (top_le_iff.mp hBound)
  have hfI := (lintegral_ofReal_ne_top_iff_integrable hfM.aestronglyMeasurable
    (Eventually.of_forall hf0)).mp hFinI
  have hSqI : Integrable (fun z : E×E => ‖z.1-z.2‖^2) π := by
    refine (hfI.const_mul 2).congr (Eventually.of_forall fun z => ?_)
    change 2*(‖z.1-z.2‖^2/2) = _
    ring
  refine ⟨?_,?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hSqI
  · have h := ENNReal.toReal_mono hR hBound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le,
      ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (mul_nonneg hm.le hε)] at h
    change m*(∫⁻ z, ENNReal.ofReal (f z) ∂π).toReal ≤ _ at h
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfM.aestronglyMeasurable] at h
    change m*(∫ z : E×E, ‖z.1-z.2‖^2/2 ∂π) ≤ _ at h
    rw [integral_div] at h
    apply (le_div_iff₀ hm).mpr
    linarith only [h]

end
end ColdStartV13.KineticRandomCost

#print axioms ColdStartV13.KineticRandomCost.smoothed_near_optimal_displacement_cost
