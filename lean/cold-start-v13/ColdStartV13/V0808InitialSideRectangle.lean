import ColdStartV13.VisitGainTimeInitialObservedSpatialOrder
import ColdStartV13.VisitGainTimeNativeFiniteSideDensity
import ColdStartV13.VisitGainTimeEverySideLikelihood
import ColdStartV13.VisitGainTimeSideTailFromHaar
import ColdStartV13.VisitInitialPairScoreRejoin
import ColdStartV13.VisitGainTimePhysicalGainChart
import ColdStartV13.VisitGainTimePairRawDensity
import ColdStartV13.SourceScheduledFisher

/-! At any actual initial time the unattenuated joint density selects ONE
conditional experiment for every precision, with its actual spatial jets
and Gaussian tail on every erased fibre. In particular there is no
intersection of uncountably many exceptional sets in the precision. -/
namespace ColdStartV13.V0808InitialSideRectangle
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff ENNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitActualNativeSideHaarConditional (sideTotal)
open ColdStartV13.VisitNativeSideLogScore (conditionalLog sidePotential)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitNativeCanonicalFibre (canonicalSpare)
open ColdStartV13.VisitNativeSideFibres (retainedSwap retainedSwap_prob)
open ColdStartV13.VisitCanonicalSideRowMass (rowMass)
open ColdStartV13.VisitCanonicalRelativeNativeDensity (positionOffset)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitCanonicalLatentObservation (observeKernel)
open ColdStartV13.VisitActualRetainedSource (split)
open ColdStartV13.VisitRetainedDensitySplit (retainedBase spareDensity)
open ColdStartV13.VisitPositiveNormalizedFibre (mass)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_price)
open ColdStartV13.VisitFullArrayChart (rowEquiv replaceRow)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)

open ColdStartV13.VisitComplementDensity (stdGaussian_eq_densityLaw stdDensity_contDiff stdDensity_pos)
open ColdStartV13.VisitSideLogDensityIdentification (continuous_density_unique)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.ScheduledComparisonLaw (length)
open ColdStartV13.SourceScheduledFisher (scheduledPreNoise)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical)
noncomputable section
set_option maxHeartbeats 1100000
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

private theorem replace_price {n : ℕ} (R : X→L[ℝ]ArraySpace n d)
    (D : X→X→X) (hD : Priced (Function.uncurry D)) : Priced (replaceRow R D) := by
  let P := fst ℝ X (ArraySpace n d)
  let Q := snd ℝ X (ArraySpace n d)
  have m := (Priced.linear R.adjoint).comp (Priced.linear Q)
  exact (Priced.linear P).pair ((Priced.linear Q).add ((Priced.linear R).comp
    ((hD.comp ((Priced.linear P).pair m)).sub m)))

theorem full_price {n : ℕ} (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (e : State d n ≃State d n) (he : ∀z,e z=chartT C.frame C.p1 R (t,z)) :
    Priced e ∧ Priced e.symm := by
  have hA : 90≤C.A := by have := C.hA; omega
  have hu : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨D,hD,_,_,_,hP,hI⟩ := actual_initial_momentum_diffeomorphism_three_price
    (depth:=0) hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hu
  have hE : e=rowEquiv R hR D := by
    apply Equiv.ext
    intro z
    rw [he z]
    change replaceRow R (fun x a=>VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x),a)) z=
      replaceRow R (fun x a=>D x a) z
    exact congrArg (fun g : X→X→X=>replaceRow R g z) (funext (fun x=>funext (fun a=>(hD x a).symm)))
  rw [hE]
  exact ⟨replace_price R (fun x z=>D x z) hP,
    replace_price R (fun x z=>(D x).symm z) hI⟩

/-- Native initial retained law and unattenuated spare kernel, normalized
position marginal, and all the actual finite precision upper/lower
likelihoods at their genuine physical gains. -/
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin (Wn C.p h)→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let S := State d (n+1)
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let j := Fin.last n
    let θ := reduced (paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂) ζ
    let c := ∑i,(θ i)^2
    let μ := rawLaw C.frame depth ξ history jstep (h+1) (Wn C.p h) time g₁ g₂ paths ζ
    let b := length (history jstep).1 (history jstep).2
    let P := scheduledPreNoise C.frame depth ξ history jstep
    let K := fun p=>raw (canonical P b ξ p) (observedColumn (spareCompletion θ) j (precisionGain p))
    let J := sidePotential (prior C) (1-t^2) (t • R.adjoint)
    ∃ (e : S≃S) (f₁ : S→ℝ) (ν : Measure S) (hν : IsProbabilityMeasure ν),
      letI := hν
      letI := retainedSwap_prob ν
      (∀z,e z=chartT C.frame C.p1 R (t,z)) ∧
      IsMarkovKernel (canonicalSpare j f₁) ∧ TameRatio f₁ 1 ∧
      ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁)) ∧
      (∀ᵐ a ∂(retainedSwap ν).fst,
        (retainedSwap ν).condKernel a=densityLaw volume (fun x=>rowMass j a f₁ x/sideTotal j a f₁)) ∧
      ∀p:ℝ,10≤p→
        ∃ f : S→ℝ, f=obs e (K p) ∧ TameRatio f 1 ∧ (μ p).map e=densityLaw (vol d (n+1)) f ∧
          ((μ p).map e).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) (absoluteGain c p) ∧
          ∀ a : ArraySpace (n+1) d,readBlock j a=0 →
            let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
            let A := positionOffset j a f₁ (sideTotal j a f₁) (J a)
            let G := Function.uncurry (relativeJointLog Q A (absoluteGain c p))
            G=conditionalLog (prior C) (1-t^2) (t • R.adjoint) j a f (sideTotal j a f) ∧
              (∀m:ℕ,ContDiff ℝ (m:WithTop ℕ∞) G) ∧
              ∃ b>0,∃ M≥0,∀z:X×X,Real.exp (-(J a z.1))*(stdDensity z.2*Real.exp (G z))≤
                M*Real.exp (-b*‖z‖^2) := by
  intro n S R j θ c μ b P K J
  have hn : 0<n := by simp [n,paddedRows]
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit _)
  obtain ⟨e,he,hE,hI,_,_⟩ := VisitGainTimeInitialFullChartPrice.actual C ht R hR
  obtain ⟨pr,pri⟩ := full_price C ht R hR e he
  obtain ⟨_,hv,hs⟩ := VisitInitialPairScoreRejoin.root_spare_geometry C.frame C.p1 hn t e he
  obtain ⟨f₁,ν,hν,hQ,_,hS,hT,hbase,hK⟩ := VisitNativeCanonicalFibre.actual C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ e hE hI pr pri hv hs
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure (retainedSwap ν) := retainedSwap_prob ν
  have htame₁ := hT
  obtain ⟨_,C₁,B₁,b₁,_,_,hC₁,hB₁,hb₁,_,_,hU₁,hL₁,_⟩ := hT
  have hP₁ (z:S) : 0<f₁ z := (mul_pos hB₁ (Real.exp_pos _)).trans_le (hL₁ z)
  refine ⟨e,f₁,ν,hν,he,hQ,htame₁,hbase,
    VisitCanonicalSidePositionKernel.actual ν j f₁ hS.continuous hP₁ hC₁ hb₁ hU₁ hbase,?_⟩
  intro p hp
  obtain ⟨f,hf,hCf,hTf⟩ := VisitGainTimeNativeFiniteSideDensity.finite C depth hξ history jstep time
    g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp e hE hI pr pri
  have hCt := VisitGainTimeInitialObservedSpatialOrder.actual C depth hξ history jstep time g₁ g₂
    paths hpaths ζ hζ₀ hζ₁ ht hp e he f hf hTf
  have htame := hTf
  obtain ⟨_,Cβ,Bβ,bβ,_,_,hCβ,hBβ,hbβ,_,_,hUβ,hLβ,_⟩ := hTf
  have hPβ (z:S) : 0<f z := (mul_pos hBβ (Real.exp_pos _)).trans_le (hLβ z)
  have hμ : (densityLaw (vol d (n+1)) f).map (split j)=
      ν ⊗ₘ observeKernel (canonicalSpare j f₁) (absoluteGain c p) := by
    rw [←hf]
    exact hK hp
  have h0 : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have h1 : c≤1/128 := (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass _ _ _ C.p1 _ _)
  have hg : (absoluteGain c p)^2<1 := by
    have hb := (VisitSparePrecisionSpeed.spare_observation_bounds h0 h1 hp).2.2.1
    have hp0 : 0<p := by linarith
    change 1/(2*p)≤1-(absoluteGain c p)^2 at hb
    linarith [show (0:ℝ)<1/(2*p) by positivity]
  have hw := VisitGainTimeEverySideLikelihood.actual ν j f₁ f hS.continuous hCf.continuous hP₁ hPβ
    hC₁ hCβ hb₁ hbβ hU₁ hUβ hbase hg hμ (prior C) (1-t^2) (t • R.adjoint)
  have hk := (VisitActualCanonicalPhaseLikelihood.actual C.frame depth hξ history jstep).2 p hp
  obtain ⟨k₀,h₀,hPos₀,hlaw₀,hraw₀,_⟩ := VisitGainTimePairRawDensity.actual C.frame depth hξ history jstep
    (h+1) (Wn C.p h) time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let γ := stdGaussian (Joint X)
  let : γ.IsOpenPosMeasure := by
    change (stdGaussian (Joint X)).IsOpenPosMeasure
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    have nz : ∀ᵐ u : Joint X ∂volume, ENNReal.ofReal (stdDensity u)≠0 :=
      ae_of_all _ (fun u=>(ENNReal.ofReal_pos.2 (stdDensity_pos u)).ne')
    exact (withDensity_absolutelyContinuous' stdDensity_contDiff.continuous.measurable.ennreal_ofReal.aemeasurable
      nz).isOpenPosMeasure
  have eq₀ : k₀=canonical P b ξ p := continuous_density_unique γ _ _ h₀.continuous hk.1.continuous
    (fun x=>(hPos₀ x).le) (fun x=>(hk.2.1 x).le) (hlaw₀.symm.trans hk.2.2)
  rw [eq₀] at hraw₀
  have rawlaw : μ p=densityLaw (vol d (n+1)) (K p) := hraw₀
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨hr,p₀⟩ := raw_jets (canonical P b ξ p) hk.1 hk.2.1
    (observedColumn (spareCompletion θ) j (precisionGain p))
  obtain ⟨mape,cf,pf⟩ := positive_C2_density_of_chart (vol d (n+1)) e hE hI (K p) hr p₀
  have ef : f=obs e (K p) := continuous_density_unique (vol d (n+1)) _ _ hCf.continuous cf.continuous
    (fun z=>(hPβ z).le) (fun z=>(pf z).le)
    (hf.symm.trans ((congrArg (Measure.map e) rawlaw).trans mape))
  refine ⟨f,ef,htame,hf,hK hp,?_⟩
  intro a ha Q A G
  have hw' := hw a ha
  change G=_ at hw'
  refine ⟨hw',?_,?_⟩
  · rw [hw']
    exact fun m=>(hCt m).2 a
  · rw [hw']
    exact VisitGainTimeSideTailFromHaar.actual (prior C) (1-t^2) (t • R.adjoint) j a f htame

#print axioms full_price
#print axioms actual
end
end ColdStartV13.V0808InitialSideRectangle
