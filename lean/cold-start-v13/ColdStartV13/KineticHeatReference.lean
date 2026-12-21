import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatShortTimeDrops
import ColdStartV13.HeatFlowVelocity
import ColdStartV13.HeatLawSemigroup

/-! Exact C¹,¹ Gibbs representative for the kinetic smoothed reference. -/
namespace ColdStartV13.KineticHeatReference
open MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatFlowVelocity ColdStartV13.HeatShortTimeDrops
open ColdStartV13.HeatLawSemigroup
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open Lean Elab Term Meta in
local elab "kin_checked%" kind:ident : term => do
  let mod := if kind.getId == `strongConvex_of_hessian then
    `ColdStartV13.GibbsLowerCurvatureTransport else `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ kind.getId))

omit [Nontrivial E] in
/-- The genuine reference heat law on each nonnegative variance has
a convex potential with the same Lipschitz constant. A second variance
adds exactly, supplying the reference at the B endpoint. -/
theorem kinetic_heat_reference {V : E→ℝ} (hV : ContDiff ℝ 1 V)
    (hconv : ConvexOn ℝ (Set.univ : Set E) V) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ V))
    (hi : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    {u b : ℝ} (hu : 0 ≤ u) :
    ∃ U : E→ℝ, ContDiff ℝ 1 U ∧ ConvexOn ℝ (Set.univ : Set E) U ∧
      LipschitzWith L (fderiv ℝ U) ∧
      Integrable (fun x => Real.exp (-U x)) (volume : Measure E) ∧
      heatLaw (gibbs V) u = gibbs U ∧
      heatLaw (gibbs U) (b^2) = heatLaw (gibbs V) (u+b^2) := by
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hi
  by_cases h : 0 < u
  · let U := heatPotential (gibbs V) u
    obtain ⟨hC,hH⟩ := convex_heat_hessian hV hconv hLip hi h
    have hCv := (kin_checked% strongConvex_of_hessian) hC hH
    rw [strongConvexOn_iff_convex] at hCv
    simp only [zero_div,zero_mul,sub_zero] at hCv
    have hL : LipschitzWith L (fderiv ℝ U) :=
      (kin_checked% fderiv_lipschitz) hC (by norm_num : 0 ≤ (0:ℝ)) L.coe_nonneg hH
    obtain ⟨hIU,hLaw⟩ := heatLaw_eq_gibbs_smoothed (gibbs V) h
    have hU : U = GaussianConvolution.smoothedPotential (gibbs V) (Real.sqrt u) :=
      heatPotential_eq_smoothed (gibbs V) h
    change Integrable (fun x => Real.exp (-GaussianConvolution.smoothedPotential (gibbs V) (Real.sqrt u) x))
      (volume : Measure E) at hIU
    change heatLaw (gibbs V) u = gibbs (GaussianConvolution.smoothedPotential (gibbs V) (Real.sqrt u)) at hLaw
    rw [← hU] at hIU hLaw
    exact ⟨U,hC.of_le (by norm_num),hCv,hL,hIU,hLaw,
      hLaw ▸ heatLaw_add (gibbs V) hu (sq_nonneg b)⟩
  · have hu0 : u = 0 := le_antisymm (le_of_not_gt h) hu
    subst u
    refine ⟨V,hV,hconv,hLip,hi,heatLaw_zero _,?_⟩
    rw [zero_add]

end
end ColdStartV13.KineticHeatReference

#print axioms ColdStartV13.KineticHeatReference.kinetic_heat_reference

#assert_standard_axioms ColdStartV13.KineticHeatReference.kinetic_heat_reference
