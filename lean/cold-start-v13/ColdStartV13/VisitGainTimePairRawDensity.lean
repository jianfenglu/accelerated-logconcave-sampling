import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitRawLogPrice

/-! Identification of the positive native density chosen by the time
pair-column proof. The reference uses the actual original universal
observed likelihood k, with the same padded attenuated raw law; a
second choice of density does not alter this pair. -/
namespace ColdStartV13.VisitGainTimePairRawDensity
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitRawLogPrice (density_unique)
open ColdStartV13.VisitRawFullDensity (fixed_ambient_density)
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController
noncomputable section
variable {grid rows d : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    ∃ k : Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k ∧
      μ=densityLaw (vol d (n+1)) (raw k b) ∧
      ∀ f,μ=densityLaw (vol d (n+1)) f→RatioTwo f→f=raw k b := by
  intro n Λ b μ
  obtain ⟨k,hk,hkpos,hK,hgain⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  let R : State d (n+1)→L[ℝ]Joint X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((lift (d:=d) b).adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let H₀ : State d (n+1)→ℝ := k ∘ R
  have hμ : μ=densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d))) H₀ :=
    hgain H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  obtain ⟨hD,hS,hP⟩ := fixed_ambient_density H₀ (hk.comp R.contDiff) (fun y=>hkpos _)
  change densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d))) H₀=
    densityLaw (vol d (n+1)) (raw k b) at hD
  have hh := hμ.trans hD
  refine ⟨k,hk,hkpos,hK,hh,?_⟩
  intro f hf hF
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨hRaw,hPos⟩ := raw_jets k hk hkpos b
  exact density_unique (vol d (n+1)) f (raw k b) hF.smooth.continuous hRaw.continuous
    (fun y=>(hF.pos y).le) (fun y=>(hPos y).le) (hf.symm.trans hh)

#print axioms actual
end
end ColdStartV13.VisitGainTimePairRawDensity
