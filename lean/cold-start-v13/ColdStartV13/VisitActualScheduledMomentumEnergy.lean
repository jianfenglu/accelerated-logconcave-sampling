import ColdStartV13.VisitActualNativeMomentumEnergy

namespace ColdStartV13.VisitActualNativeMomentumEnergy
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitSubarrayCoordinates
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Γ" => stdGaussian X

/-- On the actual scheduled refreshed phase, with original mixed tags
and reductions, there exists the actual joint likelihood used by
gain formulas and the normalized physical mark satisfies the native
global pointwise-in-precision 3p·K bound. No new likelihood law or
numerical value is assumed. -/
theorem actual_scheduled {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (phaseLaw F depth ξ history (jstep+1)) (ν.prod Γ)≠⊤)
    {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let K := (klDiv Λ (ν.prod Γ)).toReal-(klDiv Λ.fst ν).toReal
    ∃ k : Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
        =densityLaw (stdGaussian (Joint X)) k ∧
      ∀ (H nw time : ℕ), 1≤grid → ∀ (g₁ g₂ : ℝ)
        (paths : Fin nw→List (Edge grid)), Function.Injective paths →
        ∀ (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ), (∀ j,0≤ζ j) → (∀ j,ζ j≤1) →
        let n := (paddedRows grid H nw g₁ g₂).length
        let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
          (Fin.last n) (precisionGain p)
        let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
        ∀C : State d (n+1)≃State d (n+1), Continuous C → Continuous C.symm →
          (∫⁻ y,ENNReal.ofReal (‖observedMark k p b C y‖^2) ∂μ.map C)≤
            ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro Λ K
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,h₁,h₂,h₃,?_⟩
  intro H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ n b μ C hC hI
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hRaw : μ=densityLaw ((Γ).prod (stdGaussian (ArraySpace (n+1) d)))
      (fun y=>k (WithLp.toLp 2 (rawRead b y))) :=
    h₄ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  exact native_energy b hb Λ ν hKL μ hp C hC hI k h₁ h₂ h₃ hRaw

#print axioms actual_scheduled
end
end ColdStartV13.VisitActualNativeMomentumEnergy
