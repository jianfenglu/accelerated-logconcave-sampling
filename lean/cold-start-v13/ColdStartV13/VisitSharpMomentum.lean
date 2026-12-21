import ColdStartV13.VisitSharpObservationKernel
import ColdStartV13.VisitActualPathFisher
import ColdStartV13.ComparisonPhaseMeasurable
import ColdStartV13.KineticPhaseEntropyBudget
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The normalized momentum mark for the sharp functional is a jointly
measurable function of retained history, precision and both observed
coordinates. It is the mark of the literal old conditional momentum law. -/
namespace ColdStartV13.VisitSharpMomentum
open MeasureTheory ProbabilityTheory InformationTheory Filter InnerProductSpace Set
open ColdStartV13.HeatNoiseScore ColdStartV13.HeatEquation ColdStartV13.GaussianConvolution
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.RandomLengthDisintegration ColdStartV13.VisitSharpObservationKernel
open ColdStartV13.VisitActualPathFisher ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.OuterTableColumns ColdStartV13.ComparisonPhaseMeasurable
open ColdStartV13.VisitObservedPhaseWhite
open scoped ENNReal
noncomputable section

variable {A : Type*} [MeasurableSpace A] {d p : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => (X × X)

theorem logScore_measurable (κ : Kernel A X) [IsMarkovKernel κ]
    (v : A → ℝ) (hv : Measurable v) (hPos : ∀ a, 0 < v a) :
    Measurable (fun z : A × X => logDensityScore (κ z.1) (v z.1) z.2) := by
  have hEq : (fun z : A × X => logDensityScore (κ z.1) (v z.1) z.2) =
      parameterHeatScore κ v := by
    funext z
    simp only [parameterHeatScore, ite_eq_left (hPos z.1)]
  rw [hEq]
  exact parameterHeatScore_measurable κ hv

private theorem logScore_pull (π : Measure X) {v : ℝ} (hv : 0 ≤ v) (y : X) :
    (toDual ℝ X).symm (fderiv ℝ (smoothedPotential π (Real.sqrt v)) y) =
      -logDensityScore π v y := by
  have h :
      smoothedPotential π (Real.sqrt v) = fun x => -Real.log (density π v x) := by
    funext x
    simp only [density, HeatEquation.prefactor, normalizer, weight, smoothedPotential,
      Real.sq_sqrt hv, norm_sub_rev x]
  rw [h, fderiv_fun_neg, map_neg]
  rfl

/-- Formula using two jointly measurable absolute heat scores. -/
def explicit (π : Measure X) (r : ℝ) (y : X) : X :=
  let s := max 10 r
  let β := precisionGain s
  let w := β⁻¹ • y
  (β^2)⁻¹ • (logDensityScore π s⁻¹ w-logDensityScore (stdGaussian X) s⁻¹ w)

theorem explicit_eq (π : Measure X) [IsProbabilityMeasure π] {r : ℝ} (hr : 10 ≤ r) (y : X) :
    explicit π r y = (toDual ℝ X).symm (normalizedMomentumScore π r y) := by
  let β := precisionGain r
  let w := β⁻¹ • y
  have hb : 0 < β := by unfold β precisionGain; positivity
  have hby : β • w = y := by simp [w, smul_smul, hb.ne']
  have hp : 0 < r := by linarith
  have hh := actual_precision_score_pullback π hp w
  change normalizedMomentumScore π r (β • w) =
    (β^2)⁻¹ • (fderiv ℝ (smoothedPotential (stdGaussian X) (Real.sqrt r⁻¹)) w -
      fderiv ℝ (smoothedPotential π (Real.sqrt r⁻¹)) w) at hh
  rw [hby] at hh
  unfold explicit
  rw [max_eq_right hr, hh, map_smul, map_sub, logScore_pull _ (inv_nonneg.mpr hp.le),
    logScore_pull _ (inv_nonneg.mpr hp.le)]
  change (β^2)⁻¹ • (logDensityScore π r⁻¹ w-logDensityScore (stdGaussian X) r⁻¹ w) =
    (β^2)⁻¹ • (-logDensityScore (stdGaussian X) r⁻¹ w-(-logDensityScore π r⁻¹ w))
  congr 1
  abel

theorem explicit_measurable (κ : Kernel A X) [IsMarkovKernel κ] :
    Measurable (fun w : A × (ℝ × X) => explicit (κ w.1) w.2.1 w.2.2) := by
  let η : Kernel (A × ℝ) X := κ.comap (Prod.fst : A × ℝ → A) measurable_fst
  let ν := Kernel.const (A × ℝ) (stdGaussian X)
  let s := fun w : A × ℝ => max 10 w.2
  let v := fun w => (s w)⁻¹
  let β := fun w => precisionGain (s w)
  have hv : Measurable v := by unfold v s; fun_prop
  have hv₀ (w : A × ℝ) : 0 < v w := inv_pos.mpr ((by norm_num : (0:ℝ)<10).trans_le (le_max_left _ _))
  have hb : Measurable β := by unfold β s precisionGain; fun_prop
  let φ : A × (ℝ × X) → (A × ℝ) × X := fun w => ((w.1,w.2.1), (β (w.1,w.2.1))⁻¹ • w.2.2)
  have hparam : Measurable (fun w : A × (ℝ × X) => (w.1,w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hφ : Measurable φ :=
    hparam.prodMk ((hb.comp hparam).inv.smul (measurable_snd.comp measurable_snd))
  have h₁ := (logScore_measurable η v hv hv₀).comp hφ
  have h₂ := (logScore_measurable ν v hv hv₀).comp hφ
  have hc : Measurable (fun w : A × (ℝ × X) => (β (w.1,w.2.1)^2)⁻¹) :=
    ((hb.comp hparam).pow_const 2).inv
  exact hc.smul (h₁.sub h₂)

/-- A single Borel mark for all histories, using the disintegration of the
history-indexed kernel rather than choosing one unrelated version per history. -/
def mark (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ)
    (z : (Fin j → ℝ) × (ℝ × S)) : X :=
  explicit ((pastKernel F n ξ j).condKernel (z.1,z.2.2.1)) z.2.1 z.2.2.2

set_option maxHeartbeats 1000000 in
theorem mark_measurable (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) :
    Measurable (mark F n ξ j) := by
  let φ : (Fin j → ℝ) × (ℝ × S) → ((Fin j → ℝ) × X) × (ℝ × X) :=
    fun z => ((z.1,z.2.2.1),(z.2.1,z.2.2.2))
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hC := explicit_measurable (pastKernel F n ξ j).condKernel
  exact hC.comp hφ


/-- The pointwise bound is on the actual observed phase at this history,
not on an independently chosen score representation or conditioning law. -/
theorem point_energy (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (j : ℕ) (h : Fin j → ℝ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hFin : klDiv (pastKernel F n ξ j h) (ν.prod (stdGaussian X)) ≠ ⊤)
    {r : ℝ} (hr : 10 ≤ r) :
    let P := pastKernel F n ξ j h
    let K := (klDiv P (ν.prod (stdGaussian X))).toReal - (klDiv P.fst ν).toReal
    let M := observe F n ξ j (h,r)
    Integrable (fun w => ‖mark F n ξ j (h,(r,w))‖^2) M ∧
      (∫ w, ‖mark F n ξ j (h,(r,w))‖^2 ∂M) ≤ 3*r*K := by
  intro P K M
  let : IsProbabilityMeasure P := (pastKernel_markov F n ξ j).isProbabilityMeasure h
  have hdis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate _
  have hcond : (fun x => (pastKernel F n ξ j).condKernel (h,x)) =ᵐ[P.fst] P.condKernel := by
    simpa only [P,Measure.fst,Kernel.fst_apply] using
      (Kernel.condKernel_apply_eq_condKernel (pastKernel F n ξ j) h)
  let k := fun w : S => ‖mark F n ξ j (h,(r,w))‖^2
  have hk : Measurable k :=
    (((mark_measurable F n ξ j).comp (by fun_prop : Measurable (fun w : S => (h,(r,w))))).norm).pow_const 2
  have hprice : ∀ᵐ x ∂P.fst, ∀ᵐ y ∂lowerMomentumKernel P.condKernel (precisionClock r) x,
      k (x,y) ≤ 1*‖normalizedMomentumScore (P.condKernel x) r y‖^2 := by
    filter_upwards [hcond] with x hx
    exact ae_of_all _ fun y => by
      change ‖explicit ((pastKernel F n ξ j).condKernel (h,x)) r y‖^2 ≤ _
      rw [hx,explicit_eq _ hr,LinearIsometryEquiv.norm_map,one_mul]
  have he := actual_conditional_curvature_price P.fst ν P.condKernel hr zero_le_one
    k hk (fun _ => sq_nonneg _) (by simpa only [hdis] using hFin) hprice
  simp only [hdis, mul_one] at he
  have hobs : retainedLower P (precisionClock r) = M := by
    rw [show M = observe F n ξ j (h,r) from rfl, observe_apply]
    unfold retainedLower momentumObservedLaw
    congr 1
    funext z
    unfold retainedRead observeMomentum
    rw [exact_precision_observation (by linarith : 0 < r)]
  rw [hobs] at he
  exact he

/-- Absolute constant 33 for the normalized momentum score on the exact
bracket/history law, independent of the precision cap. -/
theorem bracket_energy (F : Frame p q L X) (n : ℕ) (ξ L₀ : ℝ) (hL : 1 ≤ L₀)
    (j : ℕ) (h : Fin j → ℝ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hFin : klDiv (pastKernel F n ξ j h) (ν.prod (stdGaussian X)) ≠ ⊤) :
    let P := pastKernel F n ξ j h
    let K := (klDiv P (ν.prod (stdGaussian X))).toReal - (klDiv P.fst ν).toReal
    let M := bracketLaw F n ξ L₀ j h
    let z := fun w : ℝ×S => mark F n ξ j (h,w)
    MemLp z 2 M ∧ (∫ w, ‖z w‖^2 ∂M) ≤ 33*K := by
  intro P K M z
  let : IsProbabilityMeasure P := (pastKernel_markov F n ξ j).isProbabilityMeasure h
  have hK : 0 ≤ K := by
    change 0 ≤ (klDiv P (ν.prod (stdGaussian X))).toReal - (klDiv P.fst ν).toReal
    rw [← (phase_conditional_entropy_eq P ν (stdGaussian X) hFin).2.2]
    exact ENNReal.toReal_nonneg
  let κ : Kernel ℝ S := (observe F n ξ j).comap (fun r => (h,r)) (measurable_const.prodMk measurable_id)
  have hMeas : Measurable z := (mark_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  have hSq : Measurable (fun w => ‖z w‖^2) := hMeas.norm.pow_const 2
  have hs : ∀ᵐ r ∂bracketMeasure L₀, r ∈ Set.Ioc (10:ℝ) (VisitPrecisionAverage.endPoint L₀) := by
    unfold bracketMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hpoint : ∀ᵐ r ∂bracketMeasure L₀,
      (∫⁻ w, ENNReal.ofReal (‖z (r,w)‖^2) ∂κ r) ≤ ENNReal.ofReal (r*(3*K)) := by
    filter_upwards [hs] with r hr
    have hr₀ := point_energy F n ξ j h ν hFin hr.1.le
    change Integrable (fun w => ‖z (r,w)‖^2) (κ r) ∧
      (∫ w, ‖z (r,w)‖^2 ∂κ r) ≤ 3*r*K at hr₀
    rw [← ofReal_integral_eq_lintegral_ofReal hr₀.1 (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hr₀.2.trans_eq (by ring))
  have hM : M = bracketMeasure L₀ ⊗ₘ κ := bracketLaw_apply F n ξ L₀ j h
  have hbudget : (∫⁻ w, ENNReal.ofReal (‖z w‖^2) ∂M) ≤ ENNReal.ofReal (33*K) := by
    rw [hM, show (33:ℝ)*K = 11*(3*K) by ring]
    exact VisitPrecisionFirstMoment.joint_energy L₀ hL κ _ hSq.ennreal_ofReal (by positivity) hpoint
  have hi := (lintegral_ofReal_ne_top_iff_integrable hSq.aestronglyMeasurable
    (ae_of_all _ fun w => sq_nonneg ‖z w‖)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr hi,?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudget
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => sq_nonneg ‖z w‖)
    hSq.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity : 0 ≤ 33*K)] at hh
  exact hh

end
end ColdStartV13.VisitSharpMomentum

#print axioms ColdStartV13.VisitSharpMomentum.explicit_eq
#print axioms ColdStartV13.VisitSharpMomentum.point_energy
#print axioms ColdStartV13.VisitSharpMomentum.bracket_energy
