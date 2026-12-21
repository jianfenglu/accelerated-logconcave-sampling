import ColdStartV13.VisitStackAuxiliaryBPReindex
import ColdStartV13.VisitActualScheduledMomentumEnergy

namespace ColdStartV13.VisitStackAuxiliaryBPZEnergy
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.ComparisonTableTree ColdStartV13.VisitController
open ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 950000
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

/-- Exact canonical z on the original hi observation, with the same raw
likelihood and finite-p physical chart. The raw energy 3pK is not taken
on a new coupling or multiplied by an extra inverse spare variance. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (jstep : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (phaseLaw F depth ξ hist (jstep+1)) (ν.prod γ)≠⊤) {p : ℝ} (hp : 10≤p) :
    let Λ := phaseLaw F depth ξ hist (jstep+1)
    let K := (klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal
    ∃ k : Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k ∧
      ∀ (H nw time : ℕ),1≤grid → ∀(g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)),
      Function.Injective paths → ∀ (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ),
      (∀j,0≤ζ j) → (∀j,ζ j≤1) →
      let n := (paddedRows grid H nw g₁ g₂).length
      let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
      let b := observedColumn (spareCompletion η) (Fin.last n) (precisionGain p)
      ∀ (C : State d (n+1)≃State d (n+1))
        (_hC : Continuous C) (_hI : Continuous C.symm)
        (_hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
        (_hT : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w),
      let μ := (inputLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ).map C
      let O := hi (fun x : State d (n+1)=>x.1)
        (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
      let z := fun w : Block d n=>observedMark k p b C (unpack w)
      (∫⁻ w,ENNReal.ofReal (‖z (O w)‖^2) ∂μ.prod γ)≤ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro Λ K
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (jstep+1)).1
  obtain ⟨k,hk,hk₀,hK,hPrice⟩ := VisitActualNativeMomentumEnergy.actual_scheduled (grid:=grid)
    F depth hξ hist jstep ν hKL hp
  refine ⟨k,hk,hk₀,hK,?_⟩
  intro H nw time hgrid g₁ g₂ paths hpaths ζ hζlo hζhi n η b C hC hI hS hT μ O z
  let Γ := (rawLaw F depth ξ hist jstep H nw time g₁ g₂ paths ζ p).map C
  have hLaw : (μ.prod γ).map O=Γ.map pack :=
    VisitStackAuxiliaryBPNativeLaw.actual F depth ξ hist jstep H nw time g₁ g₂ paths ζ p C hC hS hT
  have hMark : Measurable (observedMark k p b C) := by
    unfold observedMark
    exact (toDual ℝ X).symm.continuous.measurable.comp
      ((continuous_score k hk hk₀ p).measurable.comp ((rawRead_meas b).comp hI.measurable))
  have mz : Measurable z := hMark.comp (equiv d n).symm.continuous.measurable
  let A := fun w : Block d n=>ENNReal.ofReal (‖z w‖^2)
  have mA : Measurable A := (mz.norm.pow_const 2).ennreal_ofReal
  rw [VisitStackAuxiliaryBPReindex.costs μ Γ η p hLaw A mA]
  have hSame (w : State d (n+1)) : unpack (pack w)=w := (equiv d n).left_inv w
  change (∫⁻ w,ENNReal.ofReal (‖observedMark k p b C (unpack (pack w))‖^2) ∂Γ)≤_
  simp only [hSame]
  exact hPrice H nw time hgrid g₁ g₂ paths hpaths ζ hζlo hζhi C hC hI
end
end ColdStartV13.VisitStackAuxiliaryBPZEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryBPZEnergy.actual
