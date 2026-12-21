import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitObservedPhaseDensityEnvelope
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitSparePhysical

/-! The pinned baseline canonical finite-precision observed likelihood
on its original before-noise source. This is the identical carrier,
whitener and normalized likelihood formula, with only the three
directly used physical imports instead of the separate shifted score
projection/second-ratio graph. -/
namespace ColdStartV13.V0808CanonicalOldLikelihood
open Set Filter WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitObservedPhaseDensityEnvelope
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitComplementDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.HeatEquation (density prefactor weight normalizer)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

def whiteLinear {d : ℕ} (b z : ℝ) : Joint (Space d)→L[ℝ]Joint (Space d) :=
  let U := prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)
  let I := ContinuousLinearMap.id ℝ (Space d)
  U.symm.toContinuousLinearMap.comp (((b⁻¹ • I).prodMap (z • I)).comp U.toContinuousLinearMap)

theorem whiteLinear_cont {d : ℕ} (b : ℝ) : Continuous (whiteLinear (d:=d) b) := by
  unfold whiteLinear
  apply Continuous.const_clm_comp
  apply Continuous.clm_comp_const
  let I := ContinuousLinearMap.id ℝ (Space d)
  have h : Continuous (fun z : ℝ=>z • I) := by fun_prop
  exact Continuous.prod_mapL ℝ (f:=fun _ : ℝ=>b⁻¹ • I) continuous_const h

theorem whiteLinear_eq {d : ℕ} {b η : ℝ} (hb : 0<b) (hη : 0<η) :
    whiteLinear (d:=d) b η⁻¹ = (observationWhiteEquiv (E:=Space d) hb hη).toContinuousLinearMap := by
  ext y
  obtain ⟨y,rfl⟩ := (WithLp.equiv 2 (Space d×Space d)).symm.surjective y
  change whiteLinear b η⁻¹ (WithLp.toLp 2 y)=observationWhiteEquiv hb hη (WithLp.toLp 2 y)
  rw [observationWhiteEquiv_apply]
  rfl

def noise (ξ p : ℝ) := Real.sqrt (1-(precisionGain p)^2/(1+ξ))

theorem noise_measurable (ξ : ℝ) : Measurable (noise ξ) := by
  unfold noise precisionGain
  fun_prop

def canonical {d : ℕ} (P : Measure (Space d×Space d)) (b ξ p : ℝ) (y : Joint (Space d)) : ℝ :=
  let η := noise ξ p
  let W := whiteLinear b η⁻¹
  |W.det| * prefactor (Joint (Space d)) 1 *
    (∫ w,weight 1 (W y) (latentWhite b ξ (precisionGain p) η w) ∂P)/stdDensity y

theorem canonical_measurable {d : ℕ} (P : Measure (Space d×Space d)) [IsProbabilityMeasure P] (b ξ : ℝ) :
    Measurable (Function.uncurry (canonical P b ξ)) := by
  let η := noise ξ
  let W := fun p => whiteLinear (d:=d) b (η p)⁻¹
  have hη : Measurable η := noise_measurable ξ
  have hβ : Measurable precisionGain := by unfold precisionGain; fun_prop
  have hW : Measurable W := (whiteLinear_cont b).measurable.comp hη.inv
  have hD : Measurable (fun p=>(W p).det) :=
    (determinant_C2 (S:=Joint (Space d))).continuous.measurable.comp hW
  let X := fun z : ℝ×Joint (Space d)=>WithLp.toLp 2 (b⁻¹ • z.2.ofLp.1,(η z.1)⁻¹ • z.2.ofLp.2)
  let Y := fun z : (ℝ×Joint (Space d))×(Space d×Space d)=>latentWhite b ξ (precisionGain z.1.1) (η z.1.1) z.2
  have hmX : Measurable X := (WithLp.measurable_toLp _ _).comp (by
    have hZ := (WithLp.measurable_ofLp 2 (Space d×Space d)).comp
      (measurable_snd : Measurable (Prod.snd : ℝ×Joint (Space d)→Joint (Space d)))
    exact ((measurable_const (a:=b⁻¹)).smul (measurable_fst.comp hZ)).prodMk
      ((hη.inv.comp measurable_fst).smul (measurable_snd.comp hZ)))
  have hmY : Measurable Y := (WithLp.measurable_toLp _ _).comp (by
    change Measurable (fun z : (ℝ×Joint (Space d))×(Space d×Space d)=>
      (b⁻¹ • z.2.1,((η z.1.1)⁻¹*precisionGain z.1.1*(Real.sqrt (1+ξ))⁻¹) • z.2.2))
    fun_prop)
  have hF : Measurable (fun z : (ℝ×Joint (Space d))×(Space d×Space d)=>weight 1 (X z.1) (Y z)) := by
    unfold weight
    fun_prop
  have hI : Measurable (fun z : ℝ×Joint (Space d)=>∫ w,weight 1 (X z) (Y (z,w)) ∂P) :=
    hF.stronglyMeasurable.integral_prod_right.measurable
  change Measurable (fun z : ℝ×Joint (Space d) =>
    |(W z.1).det| * prefactor (Joint (Space d)) 1 *
      (∫ w,weight 1 (X z) (Y (z,w)) ∂P)/stdDensity z.2)
  exact ((((continuous_abs.measurable.comp (hD.comp measurable_fst)).mul measurable_const).mul hI).div
    (stdDensity_contDiff.continuous.measurable.comp measurable_snd))

theorem canonical_eq {d : ℕ} (P : Measure (Space d×Space d)) {b ξ p : ℝ}
    (hb : 0<b) (hη : 0<noise ξ p) :
    let W := observationWhiteEquiv (E:=Space d) hb hη
    let ρ := P.map (latentWhite b ξ (precisionGain p) (noise ξ p))
    canonical P b ξ p = fun y => |W.toContinuousLinearMap.det| * density ρ 1 (W y)/stdDensity y := by
  intro W ρ
  funext y
  unfold canonical
  dsimp only
  rw [show whiteLinear (d:=d) b (noise ξ p)⁻¹ = W.toContinuousLinearMap from whiteLinear_eq hb hη]
  unfold density normalizer ρ
  have hMap : Measurable (latentWhite (E:=Space d) b ξ (precisionGain p) (noise ξ p)) :=
    (WithLp.measurable_toLp _ _).comp (by fun_prop)
  have hWeight : Measurable (weight 1 (W y)) := by unfold weight; fun_prop
  rw [integral_map hMap.aemeasurable hWeight.aestronglyMeasurable]
  rw [mul_assoc]
  rfl

theorem actual {rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (j : ℕ) :
    let b := length (history j).1 (history j).2
    let P := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    let k := canonical P b ξ
    Measurable (Function.uncurry k) ∧
    ∀ p≥10, ContDiff ℝ 2 (k p) ∧ (∀ y,0<k p y) ∧
      (momentumObservedLaw (phaseLaw F depth ξ history (j+1)) (precisionGain p)
        (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2) =
        densityLaw (stdGaussian (Joint (Space d))) (k p) := by
  intro b P k
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) := (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hLip⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ b hLip
  refine ⟨canonical_measurable P b ξ,?_⟩
  intro p hp
  obtain ⟨hβ,_,hβ₂⟩ := precisionGain_bounds hp
  have hβ₁ : precisionGain p≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβ₂)
  have hη := (physical_observation_variance hξ hβ.le hβ₁).1
  change 0<noise ξ p at hη
  have hB := length_pos (history j).1 (history j).2
  obtain ⟨hL,hC,hP,_⟩ := actual_observed_phase_density_envelope F depth hξ history j hβ.le hβ₁
  have hK := canonical_eq P hB hη
  change k p=_ at hK
  rw [hK]
  exact ⟨hC.div stdDensity_contDiff (fun y=>(stdDensity_pos y).ne'),
    fun y=>div_pos (hP y) (stdDensity_pos y),hL.trans (volume_relative_gaussian _ hC.continuous.measurable)⟩
end
end ColdStartV13.V0808CanonicalOldLikelihood
#assert_standard_axioms ColdStartV13.V0808CanonicalOldLikelihood.canonical_measurable
#print axioms ColdStartV13.V0808CanonicalOldLikelihood.canonical_measurable
#assert_standard_axioms ColdStartV13.V0808CanonicalOldLikelihood.actual
#print axioms ColdStartV13.V0808CanonicalOldLikelihood.actual
