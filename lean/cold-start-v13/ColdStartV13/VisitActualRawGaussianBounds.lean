import ColdStartV13.VisitAmbientGaussianBounds
import ColdStartV13.VisitNativeAncestralDensity

namespace ColdStartV13.VisitActualRawGaussianBounds
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitAmbientGaussianBounds ColdStartV13.VisitObservedPhaseTwoSided
open ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualMovingGainLikelihood
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSpareRead ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitActualMixedArrayDensity
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1300000

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedAddCommGroup (S→L[ℝ]T) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] :
    NormedSpace ℝ (S→L[ℝ]T) := ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem ambient_gradient_ratio (Q : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (p : Joint X → ℝ) (hp : ContDiff ℝ 2 p) (hP : ∀ y, 0 < p y) {D : ℝ} (hD : 0 ≤ D)
    (hR : ∀ y, ‖fderiv ℝ p y‖ ≤ D*(1+‖y‖)*p y) :
    let f := fun z : X×E => pairDensity stdDensity z *
      (p (WithLp.toLp 2 (z.1,Q.adjoint z.2))/stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2)))
    ∃ M > 0, ∀ z, ‖fderiv ℝ f z‖ ≤ M*(1+‖z‖)*f z := by
  intro f
  obtain ⟨k,hk,hEq⟩ := ambient_factor Q hQ p
  let W := (coordinates Q hQ).toContinuousLinearMap
  let P := pairDensity (E:=Complement Q) p
  have hEq' : f = fun z => k*P (W z) := funext hEq
  rw [hEq']
  have hP' : ∀ t, 0 < P t := fun y => mul_pos (hP _) (stdDensity_pos _)
  have hPD : Differentiable ℝ P := (pairDensity_contDiff p hp).differentiable (by norm_num)
  have hPB := pairDensity_gradient_ratio (E:=Complement Q) p (hp.differentiable (by norm_num)) (fun y => (hP y).le) hD hR
  let M := (D+1)*(1+‖W‖)^2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,fun z => ?_⟩
  have hwd := ((hPD (W z)).hasFDerivAt.comp z W.hasFDerivAt).const_mul k
  have hC : fderiv ℝ (fun z => k*P (W z)) z = k • ((fderiv ℝ P (W z)).comp W) := hwd.fderiv
  rw [hC]
  have hN : ‖W z‖ ≤ ‖W‖*‖z‖ := W.le_opNorm z
  have hM' : (D+1)*(1+‖W z‖)*‖W‖ ≤ M*(1+‖z‖) := by
    have a : 1+‖W z‖ ≤ (1+‖W‖)*(1+‖z‖) := by nlinarith only [hN,norm_nonneg W,norm_nonneg z]
    calc
      _ ≤ (D+1)*((1+‖W‖)*(1+‖z‖))*(1+‖W‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity))
          (le_add_of_nonneg_left zero_le_one) (norm_nonneg W) (by positivity)
      _ = _ := by dsimp [M]; ring
  calc
    _ ≤ k*‖(fderiv ℝ P (W z)).comp W‖ := by
      simpa only [Real.norm_of_nonneg hk.le] using
        ContinuousLinearMap.opNorm_smul_le k ((fderiv ℝ P (W z)).comp W)
    _ ≤ k*(‖fderiv ℝ P (W z)‖*‖W‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) hk.le
    _ ≤ k*(((D+1)*(1+‖W z‖)*P (W z))*‖W‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPB (W z)) (norm_nonneg W)) hk.le
    _ = ((D+1)*(1+‖W z‖)*‖W‖)*(k*P (W z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM' (mul_nonneg hk.le (hP' (W z)).le)

theorem actual_native_raw_gaussian_bounds {grid rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1 ≤ grid)
    (g₁ g₂ : ℝ) (paths : Fin nw → List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ)
    (hζ₀ : ∀ i, 0 ≤ ζ i) (hζ₁ : ∀ i, ζ i ≤ 1) {p : ℝ} (hp : 10 ≤ p) :
    let m := (paddedRows grid H nw g₁ g₂).length+1
    ∃ f : State d m → ℝ, rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw (vol d m) f ∧ ContDiff ℝ 2 f ∧ (∀ y,0 < f y) ∧
      (∃ D > (0:ℝ),∀ y,‖fderiv ℝ f y‖ ≤ D*(1+‖y‖)*f y) ∧
      ∃ C c B b : ℝ, 0<C ∧ 0<c ∧ 0<B ∧ 0<b ∧
        (∀ y,f y ≤ C*Real.exp (-c*‖y‖^2)) ∧ (∀ y,B*Real.exp (-b*‖y‖^2) ≤ f y) := by
  intro m
  let μ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let β := precisionGain p
  obtain ⟨hb,_,hβ₁⟩ := precisionGain_bounds hp
  have hβL : 0 ≤ β := hb.le
  have hβU : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hβ₁)
  have hs := actual_observed_two_sided F depth hξ history jstep hβL hβU
  obtain ⟨z,hLaw,hC,hP,⟨D,hD,hRat⟩,C,c,B,b,hC0,hc,hB,hb,hU,hL⟩ :
      ∃ z : Joint (Space d)→ℝ,
        (momentumObservedLaw μ β (√(1-β^2))).map (WithLp.toLp 2) = densityLaw volume z ∧
        ContDiff ℝ 2 z ∧ (∀ y,0<z y) ∧
        (∃ D > (0:ℝ),∀ y,‖fderiv ℝ z y‖≤D*(1+‖y‖)*z y) ∧
        ∃ C c B b : ℝ, 0<C ∧ 0<c ∧ 0<B ∧ 0<b ∧
          (∀ y,z y ≤ C*Real.exp (-c*‖y‖^2)) ∧
          (∀ y,B*Real.exp (-b*‖y‖^2) ≤ z y) := ⟨_,hs⟩
  let n := (paddedRows grid H nw g₁ g₂).length
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let Q := lift (d:=d) (observedColumn (spareCompletion η) (Fin.last n) β)
  have hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ (Space d) :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  let Lr : State d m →L[ℝ] Joint (Space d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let g := fun x : State d m => z (Lr x)/stdDensity (Lr x)
  have hRC : ContDiff ℝ 2 g := (hC.comp Lr.contDiff).div (stdDensity_contDiff.comp Lr.contDiff)
    (fun y => (stdDensity_pos (Lr y)).ne')
  have hRP : ∀ x, 0 < g x := fun y => div_pos (hP _) (stdDensity_pos _)
  have hR : rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p =
      densityLaw ((stdGaussian (Space d)).prod (stdGaussian (ArraySpace m d))) g :=
    native_likelihood_from_retained μ H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp z
      hC.continuous.measurable hLaw
  obtain ⟨hDen,hS,hPos⟩ := fixed_ambient_density g hRC hRP
  refine ⟨_,hR.trans hDen,hS,hPos,?_ ,?_⟩
  · exact ambient_gradient_ratio Q hQ z hC hP hD.le hRat
  · exact ambient_two_sided Q hQ z hC0 hc hB hb hU hL

#print axioms ambient_gradient_ratio
#print axioms actual_native_raw_gaussian_bounds
end
end ColdStartV13.VisitActualRawGaussianBounds
