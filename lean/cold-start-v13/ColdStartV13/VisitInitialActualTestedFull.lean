import ColdStartV13.VisitInitialActualTestedExpectation
import ColdStartV13.VisitInitialPhysicalCotangent
import ColdStartV13.VisitInitialTestedCotangent
import ColdStartV13.VisitInitialRawMarkDerivative
import ColdStartV13.VisitInitialCotangentJets
import ColdStartV13.VisitInitialSourceCoefficients
import ColdStartV13.VisitActualMovingChartControls
import ColdStartV13.VisitActualInitialTimePDE
import ColdStartV13.VisitNativeObservedMoment

namespace ColdStartV13.VisitInitialActualTestedFull
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap WithLp
open ColdStartV13.VisitInitialActualTestedExpectation (rootK)
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitInitialTestedCotangent
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialRawMarkDerivative
open ColdStartV13.VisitInitialCotangentJets ColdStartV13.VisitInitialSourceCoefficients
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitActualInitialTimePDE ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitActualRawSecond ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitJetPolyPrice ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitMovingGainScore ColdStartV13.ForceMixing ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitGaussianArrayLikelihood
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitActualPositionSourceLaw ColdStartV13.VisitOuterArithmetic
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ContDiff BigOperators ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "X" => Space d

/-- Same-law first expectation on the actual initial clock, before
the Frobenius rewrite, the finite Neumann subtraction, and the
quantitative posterior regression remainder. -/
theorem actual {A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (hζZ : ζ ⟨0,by simp [paddedRows]⟩=1) {p : ℝ} (hp : 10≤p)
    (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hgrid := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let P := gibbs (scaledPotential U (Precision.a A K))
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    ∃ (k : Joint X→ℝ) (C : State d (n+1)≃State d (n+1)) (D : X→X≃X),
      ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (∀ x, C x=chartT F hgrid R (t,x)) ∧ (∀ x z,D x z=B F t x z) ∧
      ContDiff ℝ 3 (fun y : X×X=>D y.1 y.2) ∧ ContDiff ℝ 3 (fun y : X×X=>(D y.1).symm y.2) ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      μ=densityLaw (vol d (n+1)) (raw k b) ∧
      μ.map C=densityLaw (vol d (n+1)) (obs C (raw k b)) ∧
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      let f := raw k b
      let z := rawZ k p b
      let q := fun y=>sourceQ Λ p (rawRead b y)
      let Fgap := fun i y=>forceRead P R t (C y) (e i)-forceRead P R 0 y (e i)
      let Xgap := fun i y=>posScore (obs C f) (rdens P R t) (C y) (e i)-
        posScore f (rdens P R 0) y (e i)
      (∫ y,∑ i,⟪e i,z y⟫_ℝ*(Xgap i y-Fgap i y) ∂μ) =
        sampleLength (1/16) g₁ g₂ *
          ∫ y,∑ i,⟪e i,q y (rootK F t D y.1 (R.adjoint y.2) (e i))⟫_ℝ ∂μ := by
  intro F hgrid n R b μ Λ P
  let M := State d (n+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨C,f',hμ',hC,hmap,_⟩ := actual_time_density_pde hA hK hdy hCut hk hSC hU hLip x₀ hmode
    depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0 : Fin (n+1)))
  let i : IntTime := ⟨t,ht⟩
  have hc := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>C t.val) (fun t=>hC t.val t.property)
  have hC2 : ContDiff ℝ 2 (C t) := (hc.sm i).of_le (by norm_num)
  have hI2 : ContDiff ℝ 2 (C t).symm := (hc.invsm i).of_le (by norm_num)
  obtain ⟨k,hkC,hkP,_,hRaw,_,hDZ⟩ := VisitInitialRawMarkDerivative.actual F depth hξ
    history jstep H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let f := raw k b
  have hμ : μ=densityLaw (vol d (n+1)) f :=
    hRaw.trans (fixed_ambient_density (fun y : M=>k (readL b y))
      (hkC.comp (readL b).contDiff) (fun y=>hkP _)).1
  have hf := VisitAmbientGainPDE.raw_jets k hkC hkP b
  obtain ⟨g,hg,hgR⟩ := actual_native_raw_second_ratio F depth hξ history jstep
    H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hEq := density_unique (vol d (n+1)) g f hgR.smooth.continuous hf.1.continuous
    (fun y=>(hgR.pos y).le) (fun y=>(hf.2 y).le) (hg.symm.trans hμ)
  have hJet : Jet (fderiv ℝ (Real.log ∘ f)) := hEq ▸ ratio_jet hgR
  have hSp : 0<b (Fin.last n) := spare_native_positive (s*A) H nw hgrid g₁ g₂ hp ζ hζ₀ hζ₁
  have hz := raw_mark_jet k hkC hkP (precisionGain_bounds hp).1 b (Fin.last n) hSp.ne' hJet
  have hm' := actual_raw_moment F depth hξ history jstep H nw time hgrid g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hm : HasMoment (densityLaw (vol d (n+1)) f) := hμ ▸ hm'
  let : IsFiniteMeasure (densityLaw (vol d (n+1)) f) := finite_of_moment hm
  have hDiff : 0<1-t^2 := by
    nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hT : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨D,hD,_,hDS,hDI⟩ := actual_initial_momentum_diffeomorphism_three
    (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t) hT
  have he (x z : X) : D x z=B F t x z := (hD x z).trans (initial_is_b F hgrid t x z)
  have hB : Differentiable ℝ (Function.uncurry (B F t)) := by
    rw [show Function.uncurry (B F t)=(fun y : X×X=>D y.1 y.2)
      from funext (fun y=>(he y.1 y.2).symm)]
    exact hDS.differentiable (by norm_num)
  have hJ (x z v : X) :
      fderiv ℝ (B F t x) z (rootK F t D x z v) =
        fderiv ℝ (fun y=>B F t y z) x v := by
    have ha : Differentiable ℝ (D x) :=
      (hDS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    have hb : Differentiable ℝ (D x).symm :=
      (hDI.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
    change fderiv ℝ (B F t x) z
      (fderiv ℝ (D x).symm ((D x) z) (fderiv ℝ (fun y=>B F t y z) x v)) = _
    rw [←funext (he x)]
    exact DFunLike.congr_fun (pointwise_inverse (D x) ha hb z).1 _
  have hObs : μ.map (C t)=densityLaw (vol d (n+1)) (obs (C t) f) := by
    rw [hμ]
    exact (positive_C2_density_of_chart (vol d (n+1)) (C t) (hc.sm i) (hc.invsm i) f hf.1 hf.2).1
  refine ⟨k,C t,D,hkC,hkP,hC t ht,he,hDS,hDI,hc.sm i,hc.invsm i,hμ,hObs,?_⟩
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let : Fintype (Module.Free.ChooseBasisIndex ℝ M) := Fintype.ofFinite _
  let b0 := Module.Free.chooseBasis ℝ M
  have htr := tested_position_vector P R t hDiff (C t) hC2 hI2 f
    (hf.1.of_le (by norm_num)) hf.2 (rawZ k p b) e b0 hm hJet hz
    (fun j=>correction_jet hc i (e j,0))
  have hco := root_native (s*A) H nw g₁ g₂ hp ζ hζZ
  have hRHS : ∀ᵐ y ∂μ,∀ j : Fin d,
    fderiv ℝ (rawZ k p b) y (correction (C t) (e j,0) y) =
      sampleLength (1/16) g₁ g₂ •
        (sourceQ Λ p (rawRead b y) (rootK F t D y.1 (R.adjoint y.2) (e j))) := by
    filter_upwards [hDZ] with y hy
    intro j
    rw [actual_row_correction F hgrid t (C t)
      (hC2.differentiable (by norm_num)) (hI2.differentiable (by norm_num))
      R hR hB (hC t ht) y (e j) _ (hJ y.1 (R.adjoint y.2) (e j))]
    exact (hy _).trans (congrArg (fun a : ℝ=>a • _) hco)
  -- Rewrite only the original raw integrals, with the same native C and Q.
  dsimp only at htr
  rw [←hμ] at htr
  refine htr.trans ?_
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hRHS] with y hy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hy j,real_inner_smul_right]

#print axioms actual
end
end ColdStartV13.VisitInitialActualTestedFull
