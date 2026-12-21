import ColdStartV13.VisitInitialActualPairScoreRejoin
import ColdStartV13.VisitInitialRawLikelihoodUnique
import ColdStartV13.VisitInitialActualTestedFull
import ColdStartV13.VisitInitialActualForceRead
import ColdStartV13.VisitInitialCanonicalActualRisk

namespace ColdStartV13.VisitInitialActualForceAffine
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitInitialActualTestedExpectation ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialCanonicalTail ColdStartV13.VisitInitialCanonicalActualRisk
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialPositionCotangent
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitMovingGainScore ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.VisitChartContinuity ColdStartV13.VisitInitialSignedNeumann
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Original signed leading test, before applying the signed linear
functional. The same k works for every physical t. The exact
cotangent contraction is the already proved canonical Neumann
remainder integrand, not an inverse on an auxiliary tape. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) (hζZ : ζ ⟨0,by simp [paddedRows]⟩=1) {p : ℝ} (hp : 10≤p) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let a := paddedCoeff (s*A) H nw g₁ g₂
    let b := observedColumn (spareCompletion (reduced a ζ)) (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    ∀ (e : ℝ→M≃M) (f : M→ℝ), RatioTwo f → μ=densityLaw (vol d (n+1)) f →
      (∀ t∈Ioo (0:ℝ) (1/2),∀ y,e t y=chartT F hg R (t,y)) →
      let Λ := phaseLaw F depth ξ history (jstep+1)
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
      ∃ k : Joint X→ℝ, ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
        μ=densityLaw (vol d (n+1)) (raw k b) ∧
        ∀ t∈Ioo (0:ℝ) (1/2),
        let L := fun x=>Real.log (obs (e t) f x)-Real.log (rdens P R t x)
        let z := rawZ k p b
        let v := fun y : M=>Fout F t y.1 (R.adjoint y.2)
        let v₀ := fun y : M=>F.force 1 y.1
        let u₀ := fun i y=>posScore (raw k b) (rdens P R 0) y (basisDir i)
        let Q := fun y=>sourceQ Λ p (rawRead b y)
        let S := fun y : M=>fderiv ℝ (B F t y.1) (R.adjoint y.2)-1
        let D := fun y : M=>fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1
        (∫ y,∑ i : Fin d,(z y) i*((VisitFiniteSparePair.U L (e t y)) i-u₀ i y-
          ((v y) i-(v₀ y) i)) ∂μ)=
          sampleLength (1/16) g₁ g₂ * ∫ y,contraction (Q y) (canonicalRootK (S y) (D y)) ∂μ := by
  intro F hg n M R a b μ P e f hf hμ he Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  obtain ⟨k,hkC,hkP,hRawm,hScore⟩ := VisitInitialActualPairScoreRejoin.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp e f hf hμ he
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit (0:Fin (n+1)))
  refine ⟨k,hkC,hkP,hRawm,?_⟩
  intro t ht L z v v₀ u₀ Q S D
  obtain ⟨k',C,D',hk'C,hk'P,hC,hD',hDS,hDI,_hCS,_hCI,hRaw',_,hTest⟩ :=
    VisitInitialActualTestedFull.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode
      depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hζZ hp t ht
  have hkE := VisitInitialRawLikelihoodUnique.actual b hb k' k hk'C hkC hk'P hkP (hRaw'.symm.trans hRawm)
  subst k'
  have hCe : C=e t := by
    apply Equiv.ext
    intro y
    exact (hC y).trans (he t ht y).symm
  subst C
  have hV (y : M) (u : X) : forceRead P R t (e t y) u=inner ℝ (v y) u := by
    have hrt : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
    exact VisitInitialActualForceRead.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR t hrt
      (e t) (he t ht) y u
  have hV₀ (y : M) (u : X) : forceRead P R 0 y u=inner ℝ (v₀ y) u := by
    have h0 (y : M) : (Equiv.refl M) y=chartT F hg R (0,y) := by
      simp [chartT,replaceRow,initialMomentumAt,primitiveWeight]
    have h := VisitInitialActualForceRead.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
      0 (by norm_num) (Equiv.refl M) h0 y u
    change forceRead P R 0 y u=inner ℝ (Fout F 0 y.1 (R.adjoint y.2)) u at h
    simpa [Fout,v₀] using h
  have hDSx (x : X) : Differentiable ℝ (D' x) :=
    (hDS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hDIx (x : X) : Differentiable ℝ (D' x).symm :=
    (hDI.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hInv (y : M) : canonicalRootK (S y) (D y)=rootK F t D' y.1 (R.adjoint y.2) :=
    canonical_eq_rootK F t D' hD' hDSx hDIx y.1 (R.adjoint y.2)
  have hTerm (y : M) :
      (∑ i : Fin d,(z y) i*((VisitFiniteSparePair.U L (e t y)) i-u₀ i y-((v y) i-(v₀ y) i))) =
      ∑ i : Fin d,inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) (z y) *
       (posScore (obs (e t) (raw k b)) (rdens P R t) (e t y) (EuclideanSpace.basisFun (Fin d) ℝ i)-
        posScore (raw k b) (rdens P R 0) y (EuclideanSpace.basisFun (Fin d) ℝ i)-
        (forceRead P R t (e t y) (EuclideanSpace.basisFun (Fin d) ℝ i)-
          forceRead P R 0 y (EuclideanSpace.basisFun (Fin d) ℝ i))) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : EuclideanSpace.basisFun (Fin d) ℝ i=basisDir i := EuclideanSpace.basisFun_apply (Fin d) ℝ i
    have hU : (VisitFiniteSparePair.U L (e t y)) i=
        posScore (obs (e t) (raw k b)) (rdens P R t) (e t y) (basisDir i) :=
      (hScore t ht y).1 i
    rw [hi,hU,hV,hV₀]
    simp [basisDir,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left,u₀]
  simp_rw [hTerm,hInv,contraction]
  exact hTest

#print axioms actual
end
end ColdStartV13.VisitInitialActualForceAffine
