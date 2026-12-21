import ColdStartV13.VisitCanonicalPhaseJets
import ColdStartV13.VisitGainTimeSideLogRead

/-! Exact old finite-p raw Haar density smoothness at any spatial
order. The jointly canonical heated phase likelihood is first
identified with the actual original law before replacing the C²
witness, so no change of phase or of padded Gaussian layout occurs. -/
namespace ColdStartV13.VisitGainTimeNativeRawSpatialOrder
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal
open ColdStartV13.VisitCanonicalPhaseJets
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical noise)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualMovingGainLikelihood (actual_uniform_gain_likelihood)
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSpareRead ColdStartV13.VisitGainNativeSpare
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

theorem standard {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : ℕ) : ContDiff ℝ (m:WithTop ℕ∞) (stdDensity (E:=E)) := by
  unfold stdDensity
  have H : ContDiff ℝ (m:WithTop ℕ∞) (fun y : E=>‖y‖^2) := by
    simp_rw [←real_inner_self_eq_norm_sq]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  exact contDiff_const.mul ((H.neg.div_const 2).exp)

variable {d rows grid : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid)
    (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) (m : ℕ) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    ∃ f : State d n→ℝ, rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=densityLaw (vol d n) f ∧
      ContDiff ℝ (m:WithTop ℕ∞) f ∧ ∀y,0<f y := by
  intro n
  let b := length (history jstep).1 (history jstep).2
  let P := beforeNoiseLaw (phaseLaw F depth ξ history jstep) (baseLaw rows (depth+1) d) b
    (frozenImpulse F depth (history jstep).1 (history jstep).2)
  let k := canonical P b ξ p
  let γ := stdGaussian (Joint X)
  let : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
  let : IsProbabilityMeasure (phaseLaw F depth ξ history jstep) := (phaseLaw_hasMoment F depth ξ history jstep).1
  obtain ⟨_,hPLip⟩ := frozenImpulse_lipschitz F depth (history jstep).1 (history jstep).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ b hPLip
  have hb : 0<b := length_pos (history jstep).1 (history jstep).2
  obtain ⟨hβ,_,hβ₂⟩ := precisionGain_bounds hp
  have hβ₁ : precisionGain p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβ₂)
  have hη : 0<noise ξ p := (physical_observation_variance hξ hβ.le hβ₁).1
  obtain ⟨hK,hPos⟩ := VisitCanonicalPhaseJets.smooth P hb hη m
  have hActual := (VisitActualCanonicalPhaseLikelihood.actual F depth hξ history jstep).2 p hp
  obtain ⟨k₀,h₀,hPos₀,hGain₀,hGain⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  let : γ.IsOpenPosMeasure := by
    change (stdGaussian (Joint X)).IsOpenPosMeasure
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have hPosγ : ∀ᵐ u : Joint X ∂volume, ENNReal.ofReal (stdDensity u)≠0 :=
      ae_of_all _ (fun u=>(ENNReal.ofReal_pos.2 (stdDensity_pos u)).ne')
    exact (withDensity_absolutelyContinuous' stdDensity_contDiff.continuous.measurable.ennreal_ofReal.aemeasurable
      hPosγ).isOpenPosMeasure
  have he : k₀=k := VisitSideLogDensityIdentification.continuous_density_unique γ k₀ k h₀.continuous
    hK.continuous (fun y=>(hPos₀ y).le) (fun y=>(hPos y).le) (hGain₀.symm.trans hActual.2.2)
  let n₀ := (paddedRows grid H nw g₁ g₂).length
  let c := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let Q := lift (d:=d) (observedColumn (spareCompletion c) (Fin.last n₀) (precisionGain p))
  let A : State d n→L[ℝ]Joint X :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
      ((fst ℝ _ _).prod (Q.adjoint.comp (snd ℝ _ _)))
  let h := fun z : State d n=>k (A z)
  let f := fun z : State d n=>pairDensity stdDensity z*h z
  have hR : rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace n d))) h := by
    change rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace n d))) (fun z=>k (A z))
    rw [←he]
    exact hGain H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  have hH₂ : ContDiff ℝ 2 h := (hActual.1).comp A.contDiff
  have hf := (fixed_ambient_density h hH₂ (fun z=>hPos _))
  have hM : ContDiff ℝ (m:WithTop ℕ∞) h := hK.comp A.contDiff
  have hA : ContDiff ℝ (m:WithTop ℕ∞) (pairDensity (E:=ArraySpace n d) (stdDensity (E:=X))) :=
    ((standard (E:=X) m).comp contDiff_fst).mul ((standard (E:=ArraySpace n d) m).comp contDiff_snd)
  exact ⟨f,hR.trans hf.1,hA.mul hM,hf.2.2⟩

#print axioms standard
#print axioms actual
end
end ColdStartV13.VisitGainTimeNativeRawSpatialOrder
