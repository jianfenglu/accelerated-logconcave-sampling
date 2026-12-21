import ColdStartV13.VisitInitialSignedActualPair
import ColdStartV13.VisitInitialActualForceAffine
import ColdStartV13.VisitInitialNativeMarkPairMoment
import ColdStartV13.VisitInitialRawForceContinuity
import ColdStartV13.VisitInitialRawForceIntegrable
import ColdStartV13.VisitInitialActualSignedForceExpectation
import ColdStartV13.VisitInitialActualContractionIntegrable
import ColdStartV13.VisitInitialActualSignedRemainder
import ColdStartV13.VisitInitialSignedForceArithmetic

namespace ColdStartV13.VisitInitialActualSignedLeading
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitInitialActualForceAffine ColdStartV13.VisitInitialActualPairScoreRejoin
open ColdStartV13.VisitInitialRawLikelihoodUnique ColdStartV13.VisitInitialActualRawMarkPrice
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitInitialActualSignedRemainder
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialSignedPairFTC ColdStartV13.ExponentialSquareMoment
open ColdStartV13.GainActualForwardClock
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Original signed initial leading force term equals the signed
native derivative of the true C* pairing up to the strictly
priced epsilon0^4 Neumann remainder with its original coefficient.
The per-history, finite-p law stays fixed under the entire clock. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) (hDim : d≤(2:ℕ)^(Precision.bits A K s))
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) (hζZ : ζ ⟨0,by simp [paddedRows]⟩=1) {p : ℝ} (hp : 10≤p)
    (hpMax : p≤100*(Precision.bits A K s:ℝ)+10) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let T := chartT F hg R
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    let α := coeff (paddedCoeff (s*A) H nw g₁ g₂) ζ p
    let b := observedColumn (spareCompletion
      (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ)) (Fin.last n) (precisionGain p)
    let sl := sampleLength (1/16) g₁ g₂
    ∃ e : ℝ→M≃M,∃ f : M→ℝ,∃ k : Joint X→ℝ,
      RatioTwo f ∧ μ=densityLaw (vol d (n+1)) f ∧ μ=densityLaw (vol d (n+1)) (raw k b) ∧
      (∀r∈IntTime,∀y,e r y=T (r,y)) ∧
      let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
      let B := fun r=>initVel (logDensity P (1-r^2)) R r
      let V := fun r y=>adv T (e r) r y-B r y
      let law := fun r=>μ.map (fun y=>T (r,y))
      let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
        (Xdir n i) 0 (α • Sdir n i) 0 y ∂law r
      |sl*(∫ r in (0:ℝ)..(1/2),∫ y,inner ℝ (rawZ k p b y)
          (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)-
         sl*(∫ r in (0:ℝ)..(1/2),(initialCDF (s*A) r-r)*D r)|≤
        sl^2*(Precision.ε₀ A K)^4 := by
  intro F hg n M R T μ P α b sl
  let Λ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨e,f,hf,hμ,he,_,hSigned⟩ := VisitInitialSignedActualPair.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  obtain ⟨k,hkC,hkP,hKlaw,hAff⟩ := VisitInitialActualForceAffine.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hζZ hp e f hf hμ he
  obtain ⟨k',hk'C,hk'P,hKlaw',hScore⟩ := VisitInitialActualPairScoreRejoin.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp e f hf hμ he
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hkEq := VisitInitialRawLikelihoodUnique.actual b hb k' k hk'C hkC hk'P hkP (hKlaw'.symm.trans hKlaw)
  subst k'
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hμ' : μ=densityLaw (vol d (n+1)) f := hμ
  have hKlawF : densityLaw (vol d (n+1)) f=densityLaw (vol d (n+1)) (raw k b) := hμ.symm.trans hKlaw
  have hM : HasMoment μ := actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hM' : HasMoment (densityLaw (vol d (n+1)) f) := hμ' ▸ hM
  let : IsFiniteMeasure μ := finite_of_moment hM
  obtain ⟨hz,hB₀⟩ := VisitInitialActualRawMarkPrice.actual (grid:=s*A) (H:=H) (nw:=nw)
    g₁ g₂ hg ζ hζ₀ hζ₁ hp k hkC hkP P f hf hKlawF
  obtain ⟨hFC,hFF⟩ := VisitInitialRawForceContinuity.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode R hR e he
  obtain ⟨hFP,hFN,hFE⟩ := VisitInitialRawForceIntegrable.actual μ hM F R k p b hz hFC hFF
  have hFubini := VisitInitialActualSignedForceExpectation.actual μ F hg R (rawZ k p b) hFP hFN hFE
  let z := rawZ k p b
  let XF := fun r : ℝ=>∫ y,inner ℝ (z y) (Fout F r y.1 (R.adjoint y.2)) ∂μ
  let G := fun r : ℝ=>∫ y : M,contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK
    (fderiv ℝ (B F r y.1) (R.adjoint y.2)-1)
    (fderiv ℝ (fun x=>B F r x (R.adjoint y.2)) y.1)) ∂μ
  let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
  let Pair := fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂μ.map (fun y=>T (r,y))
  let k₀ := (∫ y,∑i : Fin d,(z y) i*posScore (raw k b) (rdens P R 0) y (basisDir i) ∂μ)-
    ∫ y,inner ℝ (z y) (F.force 1 y.1) ∂μ
  have hXF : IntervalIntegrable XF volume 0 (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact hFP.integral_prod_left
  have hG : IntervalIntegrable G volume 0 (1/2) :=
    (VisitInitialActualContractionIntegrable.actual hA hK hdy hCut
      hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp).2
  have hRisk : |signedFejer (s*A) G|≤(Precision.ε₀ A K)^4 :=
    VisitInitialActualSignedRemainder.actual hA hK hdy hCut hDim hk hSC hU hLip x₀ hmode depth hξ
      history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp hpMax
  have hRControls := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hMap : ∀ r∈IntTime,μ.map (fun y=>T (r,y))=μ.map (e r) := by
    intro r hr
    rw [show (fun y=>T (r,y))=⇑(e r) from (funext (he r hr)).symm]
  have hPure₀ : Integrable (fun y=>∑i : Fin d,(z y) i*posScore (raw k b) (rdens P R 0) y (basisDir i)) μ := by
    simpa only [posScore,sub_apply] using
      VisitInitialRawPairIntegrable.baseline μ hM z hz _ hB₀
  have hF₀ : Integrable (fun y=>inner ℝ (z y) (F.force 1 y.1)) μ := by
    simpa [Fout] using hFN 0 (by norm_num)
  have hAffine (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : Pair t=XF t+sl*G t+k₀ := by
    let v := fun y : M=>Fout F t y.1 (R.adjoint y.2)
    let v₀ := fun y : M=>F.force 1 y.1
    let U₀ := fun y : M=>WithLp.toLp 2 (fun i : Fin d=>posScore (raw k b) (rdens P R 0) y (basisDir i))
    let U₁ := fun y : M=>VisitFiniteSparePair.U (slice L t) (e t y)
    have hRadius : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
    have hScoreZ (y : M) : Z (slice L t) α (e t y)=rawZ k p b y := (hScore t ht y).2
    have hU₁ := VisitInitialRawPairIntegrable.actual P R t hRadius (e t)
      (hRControls.price ⟨t,ht⟩).1 (hRControls.price ⟨t,ht⟩).2 (hRControls.invsm ⟨t,ht⟩)
      f hf hM' k b p α hScoreZ
    have hU₁' : Integrable (fun y=>inner ℝ (z y) (U₁ y)) μ := by
      rw [hμ']
      refine hU₁.1.congr (ae_of_all _ fun y=>?_ )
      simp only [PiLp.inner_apply,Real.inner_apply,z,U₁]; rfl
    have hU₀' : Integrable (fun y=>inner ℝ (z y) (U₀ y)) μ := by
      simpa only [PiLp.inner_apply,Real.inner_apply,U₀] using hPure₀
    have hRest := VisitInitialForceAffineIntegral.actual μ z U₁ U₀ v v₀
      (fun y : M=>contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK
        (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
        (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1))) sl hU₁' hU₀'
      (hFN t ⟨ht.1.le,ht.2.le⟩) hF₀ (hAff t ht)
    have hPull : Pair t=∫ y,inner ℝ (z y) (U₁ y) ∂μ := by
      unfold Pair
      rw [hMap t ht,hμ']
      exact hU₁.2
    rw [hPull]
    simpa only [PiLp.inner_apply,Real.inner_apply,U₀,XF,G,k₀,v,v₀] using hRest
  refine ⟨e,f,k,hf,hμ,hKlaw,he,?_⟩
  dsimp only
  change |sl*(∫ r in (0:ℝ)..(1/2),∫ y,inner ℝ (z y)
      (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)-
      sl*(∫ r in (0:ℝ)..(1/2),(initialCDF (s*A) r-r)*
        (∫ y,∑ i : Fin d,post (rdens P R r) (slice L r)
          (initVel (logDensity P (1-r^2)) R r)
          (fun y=>adv T (e r) r y-initVel (logDensity P (1-r^2)) R r y)
          (Xdir n i) 0 (α • Sdir n i) 0 y ∂μ.map (fun y=>T (r,y))))|≤sl^2*(Precision.ε₀ A K)^4
  have hFub : (∫ r in (0:ℝ)..(1/2),∫y,inner ℝ (z y)
      (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)=signedFejer (s*A) XF := by
    simpa only [inner_sub_right] using hFubini
  rw [hFub,←hSigned]
  exact VisitInitialSignedForceScalar.rejoin hg Pair XF G sl k₀ (Precision.ε₀ A K) hXF hG hAffine hRisk

#print axioms actual
end
end ColdStartV13.VisitInitialActualSignedLeading
