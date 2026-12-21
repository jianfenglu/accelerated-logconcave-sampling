import ColdStartV13.VisitEdropActualPreNoisePoint

namespace ColdStartV13.VisitEdropNativePreNoiseLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitEdropActualNoiseLayout ColdStartV13.VisitEdropOriginalPairPack
open ColdStartV13.VisitEdropActualPreNoisePoint ColdStartV13.VisitMeanForceGaussianPairRows
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d (M p h)
local notation "I" => Input p (h+1) d

/-- Measurability of the original paired sample renderer, independent
of the current incoming phase measure. -/
theorem compiled_measurable (g₁ g₂ : ℝ) : Measurable (compiled g₁ g₂ : I→E) := by
  let u := actualDirection p (h+1) g₁ g₂
  have hPair : Measurable (fun z : I=>
      (replaceProjection (lift (d:=d) u) z.1.2 z.2.1,z.2.2)) := by
    unfold replaceProjection
    fun_prop
  exact (measurable_fst.comp measurable_fst).prodMk ((gather_measurable layout).comp hPair)

/-- Exact original output pushforward on the preserved phase and pair.
The pointwise physical comparison was already proved independently. -/
theorem to_beforeNoise (F : Frame p q L X) (hp : 1≤p) (g₁ g₂ : ℝ)
    (P : Measure (X×X)) (μ : Measure E)
    (hRead : Measurable (nativeRead F g₁ g₂ : E→X×X))
    (hIn : (P.prod (baseLaw p (h+1) d)).map (compiled g₁ g₂ : I→E)=μ) :
    μ.map (nativeRead F g₁ g₂) =
      beforeNoiseLaw P (baseLaw p (h+1) d) (length g₁ g₂) (frozenImpulse F h g₁ g₂) := by
  rw [←hIn,Measure.map_map hRead (compiled_measurable (p:=p) (h:=h) (d:=d) g₁ g₂)]
  unfold beforeNoiseLaw length
  exact Measure.map_congr (ae_of_all _ (VisitEdropActualPreNoisePoint.actual F hp g₁ g₂))

end
end ColdStartV13.VisitEdropNativePreNoiseLaw
#print axioms ColdStartV13.VisitEdropNativePreNoiseLaw.compiled_measurable
#print axioms ColdStartV13.VisitEdropNativePreNoiseLaw.to_beforeNoise
