import ColdStartV13.VisitEdropInitialConditionalMarks
import ColdStartV13.VisitInitialRawLikelihoodUnique
import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitActualPositionSourceLaw

namespace ColdStartV13.VisitEdropInitialRawConditional
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitInitialRawLikelihoodUnique ColdStartV13.VisitController
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitActualPositionSourceLaw
open ColdStartV13.VisitEdropInitialConditionalMarks
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- For any actual positive C² padded likelihood witness, the normalized
raw initial score agrees with the literal conditional physical mark on
the same law. The output also retains its exact native phase likelihood,
so changing the fixed-time density witness does not change signed Q. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y) :
    let m := (paddedRows grid H nw g₁ g₂).length
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (VisitSubarrayCoordinates.spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last m) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    μ=densityLaw (vol d (m+1)) (raw k b) →
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
        =densityLaw (stdGaussian (Joint X)) k ∧
      μ.map (Prod.fst : State d (m+1)→X)=Λ.fst ∧
      (∀ᵐ y ∂μ,rawZ k p b y=sourceZ Λ p (rawRead b y)) := by
  intro m Λ b μ hμ
  let M := State d (m+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k',hk',hkP',hK,hRaw,_,_⟩ := VisitInitialRawMarkDerivative.actual F depth hξ history
    jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let R : M→L[ℝ]Joint X := VisitMovingGainScore.readL b
  have hRaw' : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (m+1) d)))
      (fun y : M=>k' (R y)) := hRaw
  have hμ' : μ=densityLaw (vol d (m+1)) (raw k' b) :=
    hRaw'.trans (fixed_ambient_density (fun y : M=>k' (R y))
      (hk'.comp R.contDiff) (fun y=>hkP' _)).1
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have he := VisitInitialRawLikelihoodUnique.actual b hb k' k hk' hk hkP' hkP (hμ'.symm.trans hμ)
  subst k'
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : precisionGain p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hRead := mapped_raw b hb Λ μ (precisionGain p) k hk.continuous.measurable hK hRaw
  have hX : μ.map (Prod.fst : M→X)=Λ.fst := by
    change μ.map ((Prod.fst : X×X→X) ∘ rawRead b)=Λ.fst
    rw [←Measure.map_map measurable_fst (rawRead_meas b),hRead,actual_observed_cond Λ hβ hβ₁]
    exact Measure.fst_compProd _ _
  have hZ := VisitEdropInitialConditionalMarks.vec_ae Λ k hk hkP hp hK
  rw [←hX] at hZ
  refine ⟨hK,hX,?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hZ] with y hy
  exact hy (rawRead b y).2

end
end ColdStartV13.VisitEdropInitialRawConditional
#print axioms ColdStartV13.VisitEdropInitialRawConditional.actual
