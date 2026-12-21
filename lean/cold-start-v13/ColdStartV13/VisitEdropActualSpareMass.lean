import ColdStartV13.VisitActualMixedGainTape
import ColdStartV13.VisitMeanForceOriginalPairColumn

namespace ColdStartV13.VisitEdropActualSpareMass
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitMeanForceOriginalPairColumn
open scoped BigOperators
noncomputable section

/-- In the old physical source the new internal W padding has exactly
zero axis coefficients. The actual squared mass, hence actual last
spare weight, is independent of how many such true W tags are stored. -/
theorem actual (p H nw : ℕ) (g₁ g₂ : ℝ) :
    let s := sampleLength (1/16) g₁ g₂
    (∑ j, (paddedCoeff p H nw g₁ g₂ j)^2)=mass (retained p H (ones p H) s) := by
  intro s
  calc
    _ = ((paddedRows p H nw g₁ g₂).map fun x=>x^2).sum := by
      conv_rhs =>
        arg 1
        arg 2
        rw [←List.ofFn_get (paddedRows p H nw g₁ g₂)]
      simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,paddedCoeff]
    _ = mass (retained p H (ones p H) s) := by
      rw [mass_ones]
      simp only [paddedRows,List.map_cons,List.map_append,List.map_map,List.map_replicate,
        zero_pow (by decide : (2:ℕ)≠0),List.sum_cons,List.sum_append,List.sum_replicate,
        nsmul_zero,add_zero,Function.comp_def,mul_pow]
      change s^2+((physicalWeights p H).map fun w=>s^2*w.2^2).sum=_
      rw [List.sum_map_mul_left]
      ring

end
end ColdStartV13.VisitEdropActualSpareMass
#print axioms ColdStartV13.VisitEdropActualSpareMass.actual
