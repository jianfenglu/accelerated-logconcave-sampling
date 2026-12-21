import ColdStartV13.VisitStackRawSamePhaseBundle
import ColdStartV13.VisitActualScheduledMomentumEnergy
import ColdStartV13.VisitInitialRawMarkDerivative

namespace ColdStartV13.VisitStackNativeRawCertificate
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitStackRawPhaseScore ColdStartV13.VisitStackRetainedArrayScore
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A
local notation "J" => WithLp 2 (X×X)

/-- The *same* retained likelihood responsible for the true complete
raw tape density also supplies its physical p_A on every local port.
The ambient PDF, positivity, C² smoothness and array derivative are
all attached to one source witness and the same phase marginal. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X)
    [IsProbabilityMeasure ν] {p : ℝ} (hp : 10≤p)
    (b : Fin m→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (k : J→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian J) k)
    (γ : Measure S) (hRaw : γ=densityLaw ((stdGaussian X).prod (stdGaussian A))
      (fun y=>k (WithLp.toLp 2 (rawRead b y)))) :
    let β := precisionGain p
    let e := fun j=>β*b j
    let f := physicalRaw (lift (d:=d) b) k
    γ=densityLaw ((volume : Measure X).prod (volume : Measure A)) f ∧
      ContDiff ℝ 2 f ∧ (∀y,0<f y) ∧
      ContDiff ℝ 2 (rawRelative ν (lift (d:=d) b) k) ∧
      ∀ᵐ y ∂γ,∀ v : A, fderiv ℝ (rawRelative ν (lift (d:=d) b) k) y (0,v)=
        inner ℝ (lift e (z (Λ.condKernel y.1) β (normalizedRead β e y.2))) v := by
  intro β e f
  have hRead := mapped_raw b hb Λ γ β k hk.continuous.measurable hK hRaw
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hX : γ.map (Prod.fst : S→X)=Λ.fst := by
    change γ.map ((Prod.fst : X×X→X) ∘ rawRead b)=Λ.fst
    rw [←Measure.map_map measurable_fst (rawRead_meas b),hRead,actual_observed_cond Λ hβ hβ₁]
    exact Measure.fst_compProd _ _
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let q := fun y : S=>k (WithLp.toLp 2 (rawRead b y))
  have hD : ContDiff ℝ 2 q :=
    hk.comp (I.contDiff.comp (contDiff_fst.prodMk ((lift (d:=d) b).adjoint.contDiff.comp contDiff_snd)))
  have hQ : ∀y,0<q y := fun y=>hkP _
  obtain ⟨hVol,hF,hP⟩ := fixed_ambient_density q hD hQ
  refine ⟨hRaw.trans hVol,hF,hP,relative_regular ν b k hk hkP,?_⟩
  exact attached Λ ν hp b k hk hkP hK γ hX
end
end ColdStartV13.VisitStackNativeRawCertificate
#print axioms ColdStartV13.VisitStackNativeRawCertificate.actual

namespace ColdStartV13.VisitStackOriginalRawMark
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitController ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitStackRetainedArrayScore
open ColdStartV13.VisitStackNativeRawCertificate ColdStartV13.RelativeDeBruijn
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "J" => WithLp 2 (X×X)

/-- Source PDF and p_A on the original padded, tagged, spare-attenuated
array. The canonical conditional score is obtained from the exact
retained likelihood of that same phase, not a Gaussian replacement. -/
theorem actual {grid rows : ℕ} {q L : ℝ}
    (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep : ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let β := precisionGain p
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ)) (Fin.last n) β
    let e := fun j=>β*b j
    let γ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    ∃ k : J→ℝ, ContDiff ℝ 2 k ∧ (∀w,0<k w) ∧
      γ=densityLaw ((volume : Measure X).prod (volume : Measure (ArraySpace (n+1) d)))
        (physicalRaw (lift b) k) ∧ ContDiff ℝ 2 (physicalRaw (lift b) k) ∧
      (∀y,0<physicalRaw (lift b) k y) ∧ ContDiff ℝ 2 (rawRelative ν (lift b) k) ∧
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
      ∀ᵐ y ∂γ,∀ v,
        fderiv ℝ (rawRelative ν (lift b) k) y (0,v)=
          inner ℝ (lift e (z (Λ.condKernel y.1) β (normalizedRead β e y.2))) v := by
  intro n Λ β b e γ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hk,hk₀,hK,hγ,_,_⟩ := VisitInitialRawMarkDerivative.actual F depth hξ history
    jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  exact ⟨k,hk,hk₀,VisitStackNativeRawCertificate.actual Λ ν hp b hb k hk hk₀ hK γ hγ⟩
end
end ColdStartV13.VisitStackOriginalRawMark
#print axioms ColdStartV13.VisitStackOriginalRawMark.actual
