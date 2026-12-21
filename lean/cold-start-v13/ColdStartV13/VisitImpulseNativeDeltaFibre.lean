import ColdStartV13.VisitImpulseFullArrayPair
import ColdStartV13.VisitImpulseNativeLagFixture

namespace ColdStartV13.VisitImpulseNativeDeltaFibre
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseFullArrayPair
open scoped RealInnerProductSpace
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p H+1) d
local notation "B" => X×X

/-- Same two-slot linear insertion used by both native clock lanes. -/
theorem put_eq (j : Fin (size p H)) : putPair (d:=d) j=VisitImpulseSkewPhysicalRead.put j := rfl

/-- The native θ=1 law is the whole-array Haar Gibbs law. Its exact
normalizer is finite on the original physical length/precision range.
This is the law used by the signed clock test, not a product fiction. -/
theorem full_raw_source (μ : Measure X) [IsProbabilityMeasure μ] (hp₀ : 1≤p)
    (ζ : Reduction p H) {s w : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w) :
    let β := gain w
    let e := full β (retained p H ζ s)
    let U := arrayV (d:=d) μ β e
    (sourceRetainedJoint μ (axis β e) β).fst =
      ClockWeightedDivergence.law (volume : Measure Y) U ∧
    Integrable (fun y=>Real.exp (-U y)) (volume : Measure Y) := by
  intro β e U
  obtain ⟨hb,hb₂,hb₁⟩ := physical_gain hw
  have hβhalf : 1/2≤(gain w)^2 := by
    rw [hb₂,le_div_iff₀ (by linarith : 0<1+w)]
    linarith
  have he := (initial_path hp₀ ζ hs hβhalf).1
  exact source_gibbs μ hb hb₁ e he

/-- Exact raw Gibbs gradient read along the physical W/G pair,
freezing the ambient complement at its genuine input. In particular
the current is taken on the old raw input, before the impulse chart. -/
theorem pullback_score (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (e : Fin (Total p H+1)→ℝ) (j : Fin (size p H)) (y : Y) :
    let w := pair j y
    let U := arrayV μ β e
    let P := putPair (d:=d) j
    HasFDerivAt (fun z : B=>U (y+P (z-w)))
      (referenceCovector w-pA μ β e j y) w := by
  intro w U P
  let R := fibre (d:=d) j y
  have hR : HasFDerivAt R P w :=
    (((VisitImpulseSkewPhysicalRead.put j).hasFDerivAt.comp (pair j y)
      ((hasFDerivAt_id _).sub_const _)).const_add y)
  have hy : R w=y := fibre_self j y
  have hu : HasFDerivAt U (fderiv ℝ U y) (R w) := by
    rw [hy]
    exact ((actual_C2 μ hβ e).differentiable (by norm_num) y).hasFDerivAt
  change HasFDerivAt (U ∘ R) (referenceCovector w-pA μ β e j y) w
  apply (hu.comp w hR).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (arrayV μ β e) y (putPair j v)=referenceCovector w v-pA μ β e j y v
  rw [score_direction μ hβ]
  have href : inner ℝ y (putPair j v)=referenceCovector w v := reference j y v
  rw [href,(lift e).adjoint_inner_right]; rfl

/-- The actual θ=1 raw test has zero score on W and retains exactly
g zβ on G. No conditional normalization is differentiated. -/
theorem retained_pA (μ : Measure X) (β : ℝ) (ζ : Reduction p H)
    (j : Fin (size p H)) (s : ℝ) (y : Y) :
    let e := full β (retained p H ζ s)
    let g := s*reduced p H ζ j
    let z₀ := z μ β (normalizedRead β e y)
    pA μ β e j y=(innerSL ℝ (g • z₀)).comp (ContinuousLinearMap.snd ℝ X X) := by
  intro e g z₀
  apply ContinuousLinearMap.ext
  intro v
  have he : localRetained ζ j s 1=retained p H ζ s := by
    funext k
    simp [localRetained]
  have hcol : (lift e).adjoint (putPair j v)=g • v.2 := by
    have hh := VisitImpulseSkewPhysicalRead.original_pair_coeff ζ j β s v
    dsimp only at hh
    rw [he] at hh
    exact hh
  change inner ℝ (lift e z₀) (putPair j v)=inner ℝ (g • z₀) v.2
  rw [←(lift e).adjoint_inner_right,hcol,real_inner_smul_right,real_inner_smul_left]

end
end ColdStartV13.VisitImpulseNativeDeltaFibre
#print axioms ColdStartV13.VisitImpulseNativeDeltaFibre.full_raw_source
#print axioms ColdStartV13.VisitImpulseNativeDeltaFibre.pullback_score
#print axioms ColdStartV13.VisitImpulseNativeDeltaFibre.retained_pA
