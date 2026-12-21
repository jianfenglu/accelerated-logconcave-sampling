import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatReverseExpTests
import ColdStartV13.HeatReverseL2

/-! V13 Eq. (reverse-heat) for finite-second-moment marginals, with the
actual Gaussian transition coupling and no intermediate analytic premise. -/
namespace ColdStartV13.HeatReverseTheorem
open Set MeasureTheory InformationTheory
open ColdStartV13.HeatTail ColdStartV13.GibbsCurvature ColdStartV13.TransportFromLSI
open ColdStartV13.HeatReverseDual ColdStartV13.HeatReverseExpTests ColdStartV13.HeatReverseL2
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact combined half-entropy and transport cost under the true
Gaussian reference transition. -/
theorem reverseHeat_gibbs_of_second_moments {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (p : Measure E) [IsProbabilityMeasure p] (hp2 : MemLp (fun x : E => x) 2 p)
    (hρ2 : MemLp (fun x : E => x) 2 (gibbs U)) {t : ℝ} (ht : 0 < t)
    (Q : Measure (E×E)) [IsProbabilityMeasure Q] (hfst : Q.fst = p)
    (hsnd : Q.snd = heatLaw (gibbs U) t) :
    ENNReal.ofReal t⁻¹ * primalHalfW2Sq p (gibbs U) + klDiv p (gibbs U)/2 ≤
      klDiv Q (heatReferenceJoint (gibbs U) t) := by
  let ρ := gibbs U
  let : IsProbabilityMeasure ρ := gibbs_probability hi
  by_cases hfin : klDiv Q (heatReferenceJoint ρ t) = ⊤
  · change (_ : ℝ≥0∞) ≤ klDiv Q (heatReferenceJoint ρ t)
    rw [hfin]
    exact le_top
  have hproj := klDiv_map_le Q (heatReferenceJoint ρ t)
    (show Measurable (Prod.fst : E×E → E) from measurable_fst)
  change klDiv Q.fst (heatReferenceJoint ρ t).fst ≤ _ at hproj
  rw [hfst,heatReferenceJoint_fst] at hproj
  have hp : p ≪ ρ := (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hfin hproj)).1
  obtain ⟨T,_,hTi,hTL,_,hTmap,hL2⟩ := heat_probability_reverse_L2 hU hconv hLip hi ht
  have htm : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  have hc := (hTL t htm).continuous
  have hci := (hTi t htm).continuous
  exact reverseHeat_of_exponential_tests ρ p hp2 hρ2 ht (T t) hc hci (hTmap t htm)
    Q hfst hsnd (fun φ _ => reverseHeat_exp_test_of_L2 ρ p hp ht (T t) hci φ (hL2 φ hci))

end
end ColdStartV13.HeatReverseTheorem

#assert_standard_axioms ColdStartV13.HeatReverseTheorem.reverseHeat_gibbs_of_second_moments
#print axioms ColdStartV13.HeatReverseTheorem.reverseHeat_gibbs_of_second_moments
