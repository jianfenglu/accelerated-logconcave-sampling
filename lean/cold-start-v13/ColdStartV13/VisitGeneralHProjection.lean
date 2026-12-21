import ColdStartV13.VisitGeneralGainMatrix
import ColdStartV13.VisitClockPositionInput
import ColdStartV13.VisitClockCurvatureInput
namespace ColdStartV13.VisitGeneralHProjection
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainBudget ColdStartV13.VisitGeneralGainMatrix
open ColdStartV13.VisitPositionClockOUPrice ColdStartV13.VisitClockPositionInput ColdStartV13.VisitClockCurvatureInput
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedPositionScore
open ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitActualPositionOUPrice (lowerRelativeLog actual_selected_position_OU_price)
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUTimeBudget (fibreEnergy)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.VisitSpareMehlerMark (retained_law_likelihood_tilt)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.RetainedWarmLikelihood (ell retainedLaw)
open private tilted_const_add from ColdStartV13.GainHeatTiltLaw
open scoped ContDiff Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X


open ColdStartV13.VisitPositionMixedScore ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.OUIntegratedMark ColdStartV13.VisitMomentumCurvatureContraction
open ColdStartV13.VisitRetainedCurvatureContraction
variable {g dg : ℝ→ℝ} {a v σ η : ℝ}
theorem position (ν : Measure X) [IsProbabilityMeasure ν]
    (κ hi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel hi]
    (C : Chart g dg a v σ η) (hHi : ∀x,hi x=retainedLaw (κ x) (g v))
    (A : X→ℝ) (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀p,0≤χ p ∧ χ p≤1) :
    let μ := ν ⊗ₘ hi
    let ρ := volume.restrict (Icc a (a+1))
    let t := time g v
    let U := relativeJointLog κ A (g v)
    let G := fun p => Function.uncurry (relativeJointLog κ A (exp (-t p)*g v))
    let f := fun q : S => upperPositionScore U q.1 q.2
    (∀ᵐo∂Γ,Differentiable ℝ (fun x => U x o)) →
    StronglyMeasurable f → MemLp f 2 μ → Measurable (Function.uncurry (fibreEnergy hi f)) →
    (∀ᵐp∂ρ, ContDiff ℝ 2 (G p)) →
    (∀ᵐp∂ρ,∀x o,derivativeEnvelope Γ U (t p) o x) →
    (∀ᵐp∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) →
    (∫p,χ p*(∫o,mixedEnergy (G p) o ∂retainedLower μ (t p)) ∂ρ)≤
      (v^2/(2*σ))*(∫z,‖f z‖^2 ∂μ) := by
  intro μ ρ t U G f hD hF hf hMeas hG hEnv hI
  have hvv : v∈Icc a v := ⟨by linarith [C.gap],le_rfl⟩
  have hg0 := C.positive _ hvv
  have hg := (C.bounds hvv).1
  have hg1 : (g v)^2<1 := by linarith
  have ht : Measurable t := measurable_const.sub (Real.measurable_log.comp C.measurable)
  let H := fun p => ∫⁻x,fibreEnergy hi f (t p) x ∂ν
  have hHm : Measurable H := ((hMeas.comp ((ht.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
  have hB := mark_budget C.toWindow ν hi hF hf hMeas
  change (∫⁻p,H p ∂ρ)≤ENNReal.ofReal (v^2/σ)*ENNReal.ofReal (∫z,‖f z‖^2 ∂μ) at hB
  have hbF : ENNReal.ofReal (v^2/σ)*ENNReal.ofReal (∫z,‖f z‖^2 ∂μ)≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin := ne_top_of_le_ne_top hbF hB
  have hiH := integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hfin
  have hreal : (∫p,(H p).toReal ∂ρ)≤(v^2/σ)*(∫z,‖f z‖^2 ∂μ) := by
    have he := ENNReal.toReal_mono hbF hB
    have hσ := C.rate
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at he
    exact (integral_toReal hHm.aemeasurable (ae_lt_top hHm hfin)).trans_le he
  have hiχ : Integrable (fun p => χ p*((H p).toReal/2)) ρ :=
    (hiH.div_const 2).mono' (hχM.mul (hHm.ennreal_toReal.div_const 2)).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (hχ p).1 (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (hχ p).2)
  have proj : ∀ᵐp∂ρ,∀x o,posScore (G p) (x,o)=ouMark (hi x) (fun z => f (x,z)) (t p) o := by
    filter_upwards [hG,hEnv,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=a+1))] with p hp he hpr
    intro x o
    have ht' := (attenuation C.toWindow hpr).1
    have hκ := (hHi x).trans (relative_joint_likelihood_tilt κ A hg1 x).2
    rw [posScore_eq_gradient _ _ (hp.differentiable (by decide) (x,o)), hκ]
    have hEq (y : X) := tied_likelihood_lower_log κ A ht' hg0 hg1 y o
    have hFun := funext hEq
    change gradient (fun y => relativeJointLog κ A (exp (-t p)*g v) y o) x=_
    rw [← hFun]
    unfold gradient
    rw [fderiv_sub_const]
    exact position_score_mark_exact Γ U ht' o x hD (relative_joint_likelihood_tilt κ A hg1 x).1 (he x o)
  calc
    _ = ∫p,χ p*((H p).toReal/2) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hG,hI,proj] with p hp hI hp'
      have hh := retained_fibre_mixed_energy ν hi f (t p) (G p) hp hp' hI
      have h0 : 0≤2*(∫o,mixedEnergy (G p) o ∂retainedLower μ (t p)) :=
        mul_nonneg (by norm_num) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      dsimp only [H]; rw [hh,ENNReal.toReal_ofReal h0]; ring
    _ ≤ ∫p,(H p).toReal/2 ∂ρ := integral_mono hiχ (hiH.div_const 2) fun p => mul_le_of_le_one_left (by positivity) (hχ p).2
    _ ≤ _ := by rw [integral_div]; nlinarith only [hreal,show v^2/σ=2*(v^2/(2*σ)) by ring,show (v^2/σ)*(∫z,‖f z‖^2 ∂μ)=2*((v^2/(2*σ))*(∫z,‖f z‖^2 ∂μ)) by ring]
theorem curvature (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {β : ℝ} (C : Chart g dg a v σ η)
    (hβ₀ : 0<β) (hβ : β^2<1) (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (A : X→ℝ) (M : X → X →L[ℝ] X) :
    let hi := ν ⊗ₘ κhi
    let wh := fun z : S => weightedScore (κ z.1) (M z.1) β z.2
    let G := fun p => Function.uncurry (relativeJointLog κ A (Real.exp (-time g v p)*β))
    StronglyMeasurable wh → MemLp wh 2 hi →
    (∀ᵐ p ∂volume.restrict (Icc a (a+1)), ContDiff ℝ 2 (G p) ∧
      StronglyMeasurable (fun z : S => M z.1 (momScore (G p) z))) →
    ∀ᵐ p ∂volume.restrict (Icc a (a+1)),
      let low := retainedLower hi (time g v p)
      let wl := fun z : S => M z.1 (momScore (G p) z)
      MemLp wl 2 low ∧ (∫ z, ‖wl z‖^2 ∂low) ≤ ∫ z, ‖wh z‖^2 ∂hi := by
  intro hi wh G hMh hW hLo
  filter_upwards [hLo,ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a (a+1)))]
    with p hp hpI
  have ht := (attenuation C.toWindow hpI).1
  have hEq : (fun z : S => M z.1 (momScore (G p) z)) =
      fun z : S => weightedScore (κ z.1) (M z.1) (Real.exp (-time g v p)*β) z.2 :=
    funext fun z => weighted_momScore_eq κ A _ M z (hp.1.differentiable (by norm_num) z)
  obtain ⟨hM,hLe⟩ := actual_retained_curvature_score_contraction ν κ κhi ht hβ₀ hβ hHi M hMh
    (hEq ▸ hp.2) hW
  refine ⟨hEq.symm ▸ hM,?_⟩
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) hLe
  exact congrArg (fun d : X => ‖d‖^2) (congrFun hEq z)

end
end ColdStartV13.VisitGeneralHProjection
#print axioms ColdStartV13.VisitGeneralHProjection.position
#print axioms ColdStartV13.VisitGeneralHProjection.curvature
