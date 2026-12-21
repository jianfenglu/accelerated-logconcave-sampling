import ColdStartV13.VisitObservedPairIntegrable
import ColdStartV13.VisitGainIntegralFlux
import ColdStartV13.VisitActualUniformGainTail
namespace ColdStartV13.VisitIdentifiedGainFlux
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree
open private precisionGain_bounds column_geometry from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitNativeGainReadJet
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitMovingGainMoment
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualArrayEnvelope
open scoped ENNReal


open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualGainDerivative
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
noncomputable section
set_option maxHeartbeats 1000000

open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitPricedObservedScore
open ColdStartV13.VisitRawLogPrice ColdStartV13.VisitActualRawSecond ColdStartV13.VisitRawScoreGainVelocity
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitGainDivergenceCancellation ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment


open Filter Set
open scoped Topology
open ColdStartV13.VisitActualUniformGainTail ColdStartV13.VisitGainOperatorJet
open ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitFixedGainFields
open ColdStartV13.VisitMovingPairMaterial ColdStartV13.VisitEulerianDensityPair
set_option maxHeartbeats 2200000
/-- The actual expected-score angular pair formula: two original directions
can move. Original dynamics, genuine previous-refresh/padded law and
translated Gibbs reference, with no inserted DCT, moment, PDE, adjoint, or
score-jet assumptions. The fixed ancestral/endpoint chart has precisely the
native priced-three certificate. -/
theorem actual_flux {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (jstep : ℕ) {p : ℝ} (hp : 10 ≤ p) :
    ∃ k : Joint (Space d) → ℝ, ContDiff ℝ 2 k ∧ (∀ z, 0<k z) ∧
    ∀ (H nw time : ℕ) (_hgrid : 1≤grid) (g₁ g₂ : ℝ)
      (paths : Fin nw → List (Edge grid)) (_hpaths : Function.Injective paths)
      (ζ : ℝ→Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (t : ℝ)
      (_hz : ∀ᶠ s in 𝓝 t,∀ i,0≤ζ s i ∧ ζ s i≤1) (_hζ : ∀ i,ContDiffAt ℝ 2 (fun s=>ζ s i) t),
    let n := (paddedRows grid H nw g₁ g₂).length
    ∀ (C : State d (n+1) ≃ State d (n+1)) (_hC : PricedThird (⇑C))
      (_hi : Priced (⇑C.symm)) (_hI : ContDiff ℝ 3 C.symm)
      (prior : Measure (Space d)) [IsProbabilityMeasure prior] (r : ℝ) (_hr : 0<r)
      (D : ArraySpace (n+1) d→L[ℝ]Space d) (u v : ℝ→State d (n+1))
      (_hu : ContDiffAt ℝ 1 u t) (_hv : ContDiffAt ℝ 1 v t),
      let b := fun s=>col H nw g₁ g₂ (ζ s) p
      let db := fun i=>deriv (fun s=>b s i) t
      let W := push C (full k (b t) db)
      let M := fun s=>rawLaw F depth ξ history jstep H nw time g₁ g₂ paths (ζ s) p
      let f := fun s=>obs C (raw k (b s))
      let L := fun s y=>Real.log (f s y/ref prior r D y)
      let A := purePart (L t) (ref prior r D) W (u t) (deriv u t) (v t) (deriv v t)
      HasDerivAt (fun s=>∫ y,dir (L s) (u s) y*dir (L s) (v s) y ∂(M s).map C)
        (∫ y,A y + bil (L t) W (u t) (v t) y + bil (L t) W (v t) (u t) y ∂(M t).map C) t ∧
      Integrable (fun y=>A y + bil (L t) W (u t) (v t) y + bil (L t) W (v t) (u t) y) ((M t).map C) ∧
      (∀ᶠ s in 𝓝 t,Integrable (fun y=>dir (L s) (u s) y*dir (L s) (v s) y) ((M s).map C)) ∧
      (∀ s, (∀ i,0≤ζ s i ∧ ζ s i≤1) →
        M s = densityLaw (vol d (n+1)) (raw k (b s)) ∧ (M s).map C = densityLaw (vol d (n+1)) (f s)) := by
  obtain ⟨k,hk,hpk,hSk,Hk⟩ := actual_uniform (grid:=grid) F depth hξ history jstep hp
  refine ⟨k,hk,hpk,?_⟩
  intro H nw time hg g₁ g₂ paths hpaths ζ t hz hζ n C hC hi hI prior _ r hr D u v hu hv b db W M f L A
  obtain ⟨K,a,hK,ha,hall⟩ := Hk H nw hg g₁ g₂
  have hnow : ∀ i,0≤ζ t i ∧ ζ t i≤1 := mem_of_mem_nhds hz
  let Q := fun s=>readL (d:=d) (b s)
  have hMass := paddedCoeff_mass grid H nw hg g₁ g₂
  have hb (i) : ContDiffAt ℝ 2 (fun s=>b s i) t := observed_gain_jet _ hMass ζ t hnow hζ hp i
  have hQ : ContDiffAt ℝ 2 Q t := by
    have he : Q=fun s=>readL (d:=d) 0+velCoeffs (b s) := funext (fun s=>read_split (b s))
    rw [he]
    exact contDiffAt_const.add ((velCoeffs (n:=n+1) (d:=d)).contDiff.contDiffAt.comp t (contDiffAt_pi.mpr hb))
  have hdb (i) : HasDerivAt (fun s=>b s i) (db i) t := ((hb i).differentiableAt (by norm_num)).hasDerivAt
  have ht := VisitActualGainTangent.observed_gain_tangent _ hMass ζ t hnow hζ hp
  let g := pairDensity (E:=ArraySpace (n+1) d) (stdDensity (E:=Space d))
  have hgR : RatioTwo g :=
    ((std_ratio_two (E:=Space d)).comp_linear (ContinuousLinearMap.fst ℝ (Space d) (ArraySpace (n+1) d))).prod
      ((std_ratio_two (E:=ArraySpace (n+1) d)).comp_linear (ContinuousLinearMap.snd ℝ (Space d) (ArraySpace (n+1) d)))
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have hTail : ∀ᶠ s in 𝓝 t,∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2) :=
    hz.mono (fun s hs=>(hall time paths hpaths (ζ s) hs).2)
  have hM (s : ℝ) (hs : ∀ i,0≤ζ s i ∧ ζ s i≤1) : M s=densityLaw m (raw k (b s)) :=
    (hall time paths hpaths (ζ s) hs).1
  let raw₀ := raw k (b t)
  obtain ⟨p₀,hlaw,hR⟩ := actual_native_raw_second_ratio F depth hξ history jstep H nw time hg g₁ g₂
    paths hpaths (ζ t) (fun i=>(hnow i).1) (fun i=>(hnow i).2) hp
  have hj := raw_jets k hk hpk (b t)
  have heq : p₀=raw₀ := density_unique m _ _ hR.smooth.continuous hj.1.continuous
    (fun z=>(hR.pos z).le) (fun z=>(hj.2 z).le) (hlaw.symm.trans (hM t hnow))
  have hRaw : RatioTwo raw₀ := heq ▸ hR
  have hS := ratio_jet hRaw
  have hIso := actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ (ζ t) (fun i=>(hnow i).1) (fun i=>(hnow i).2) hp
  have hbW := raw_vel_jet k hk hpk (b t) db hIso hS
  obtain ⟨hW,hD⟩ := priced_zero_div C hC hi hI _ hbW (full_zero k hk hpk b db t hdb ht)
  have hObs := priced_observed_score C hC hi hI raw₀ (hRaw.smooth.differentiable (by norm_num)) hRaw.pos hS
  obtain ⟨_,_,hLip⟩ := hC.price
  have hMom : HasMoment ((densityLaw m raw₀).map C) := by
    rw [show densityLaw m raw₀=M t from (hM t hnow).symm]
    exact map_lipschitz hLip.lip (actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂
      paths hpaths (ζ t) (fun i=>(hnow i).1) (fun i=>(hnow i).2) hp)
  have hPDE := observed_gain_strong k hk hpk b db t hdb ht C (hC.smooth.of_le (by norm_num)) (hI.of_le (by norm_num))
  have h := VisitGainIntegralFlux.combined m C hC hi hI g (ref prior r D) hgR (reference_ratio prior hr D) k hk hpk hSk
    Q u v t hQ hu hv hK.le ha hTail W hW hD hObs hMom hPDE
  let integr := fun s y=>dir (L s) (u s) y*dir (L s) (v s) y
  let val := fun y=>A y + bil (L t) W (u t) (v t) y + bil (L t) W (v t) (u t) y
  change HasDerivAt (fun s=>∫ y,integr s y ∂(densityLaw m (raw k (b s))).map C)
    (∫ y,val y ∂(densityLaw m raw₀).map C) t at h
  have he : (fun s=>∫ y,integr s y ∂(M s).map C) =ᶠ[𝓝 t]
      fun s=>∫ y,integr s y ∂(densityLaw m (raw k (b s))).map C := by
    filter_upwards [hz] with s hs
    rw [hM s hs]
  have h' := h.congr_of_eventuallyEq he
  refine ⟨h'.congr_deriv (by rw [hM t hnow]),?_,?_,?_⟩
  · have hden := positive_C2_density_of_chart m C hC.smooth hI raw₀ hRaw.smooth hRaw.pos
    have hzMom := hden.1 ▸ hMom
    let : IsFiniteMeasure (densityLaw m (f t)) := finite_of_moment hzMom
    have HH := integrated m (f t) (ref prior r D) W (hden.2.1.of_le (by norm_num)) hden.2.2
      (reference_ratio prior hr D) hObs hW hD hzMom (u t) (deriv u t) (v t) (deriv v t)
    rw [hM t hnow]; exact hden.1.symm ▸ HH.2.1
  · filter_upwards [hz] with s hs
    obtain ⟨p',hlaw2,hR'⟩ := actual_native_raw_second_ratio F depth hξ history jstep H nw time hg g₁ g₂
      paths hpaths (ζ s) (fun i=>(hs i).1) (fun i=>(hs i).2) hp
    have hj' := raw_jets k hk hpk (b s)
    have heq' := density_unique m _ _ hR'.smooth.continuous hj'.1.continuous
      (fun x=>(hR'.pos x).le) (fun x=>(hj'.2 x).le) (hlaw2.symm.trans (hM s hs))
    have hm' := actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths (ζ s)
      (fun i=>(hs i).1) (fun i=>(hs i).2) hp
    change HasMoment (M s) at hm'
    rw [hM s hs] at hm' ⊢
    exact VisitObservedPairIntegrable.score_pair m C hC hi hI _ _ (heq' ▸ hR') (reference_ratio prior hr D)
      hm' (u s) (v s)
  · intro s hs
    have hj' := raw_jets k hk hpk (b s)
    refine ⟨hM s hs,?_⟩
    rw [hM s hs]; exact (positive_C2_density_of_chart m C hC.smooth hI _ hj'.1 hj'.2).1
end
end ColdStartV13.VisitIdentifiedGainFlux
#print axioms ColdStartV13.VisitIdentifiedGainFlux.actual_flux

