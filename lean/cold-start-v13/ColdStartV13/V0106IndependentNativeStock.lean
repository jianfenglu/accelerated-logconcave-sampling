import ColdStartV13.V0106PhysicalHeatTarget
import ColdStartV13.V0106SeedEntropy
import ColdStartV13.VisitSharpPhysicalHistory
import ColdStartV13.V0903QuantitativeRefreshActual
import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.V0106SourceHeat
import ColdStartV13.V0106SharpLinear
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.KineticUnitReference
import ColdStartV13.Quadrature
import ColdStartV13.StandardAxiomAudit

/-! Exact independent stock data for the all-prefix source step. The
same original realized phase, Gibbs heat target, and canonical sharp
pair are used. Neither gain/time nor terminal projection is imported. -/
namespace ColdStartV13.V0106IndependentNativeStock
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open VisitArrayConditioning ClockScheduledHstarPrice VisitController
open VisitSharpPhysicalHistory Quadrature KineticActualHistoryAveraging
open KineticLengthHistoryLaw KineticSourceClockSelector KineticCanonicalFisherHistory
open PhysicalLengthReplay
open ComparisonEntropySchedule ScheduledComparisonLaw RandomLengthDisintegration
open ModerateInitializationEntropy ModerateInitializationMoments GibbsCurvature HeatTail
open VisitImpulseNativeRootAvLog V0106NativeSourceEntropy KineticUnitReference
open KineticPhaseEntropyBudget VisitSharpObservationKernel Precision
open V0903QuantitativeRefreshLengths
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}

abbrev n (C : Data d) := C.H-1
abbrev θ (C : Data d) := ξ C.A C.k C.κ
abbrev V (C : Data d) := J (scaledPotential C.U C.a)

theorem theta_pos (C : Data d) : 0<θ C :=
  mul_pos (by norm_num) (Real.sqrt_pos.2
    (Precision.m_pos ((by decide : 1≤16).trans C.k16) (zero_le_one.trans C.hk)))

theorem oldKL (C : Data d) (h0 : C.U 0=0) (hm : ∀x,C.U 0≤C.U x)
    (hist : ℕ→ℝ×ℝ) (j : ℕ) :
    klDiv (phaseLaw C.frame (n C) (θ C) hist j)
      ((gibbs (V C)).prod (stdGaussian (Space d)))≠⊤ := by
  let : IsProbabilityMeasure (ref C) := prior_probability C
  rw [←show HeatTail.heatLaw (ref C) 1=gibbs (V C) from physical_heat_target C]
  cases j with
  | zero => exact V0106SeedEntropy.normalized_seed_finite C h0 hm
  | succ j =>
    exact (VisitTerminalScheduledSourceEntropy.actual C.frame (n C) (theta_pos C) hist j (ref C)).1

/-- Warm exact old/pre-noise/maximum finiteness on all actual realized
histories, including the unshifted Gaussian seed. -/
theorem finite_rows [Nontrivial (Space d)] (C : Data d) (h0 : C.U 0=0) (hm : ∀x,C.U 0≤C.U x)
    (hist : ℕ→ℝ×ℝ) (j : ℕ) :
    let _ : IsProbabilityMeasure (ref C) := prior_probability C
    let Λ := phaseLaw C.frame (n C) (θ C) hist j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (θ C) hist j).1
    let k := pastLengths j hist
    sourcePhaseEntropy C.frame (n C) (θ C) j (gibbs (V C)) k ≠ ⊤ ∧
      (∫⁻s,preNoiseEntropy C.frame (n C) (θ C) (ref C) j (k,s) ∂lengthScalarLaw)≠⊤ ∧
      C.maximum j Λ≠⊤ := by
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let Λ := phaseLaw C.frame (n C) (θ C) hist j
  let ν := gibbs (V C)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (θ C) hist j).1
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (gibbs (V C))
    rw [← show HeatTail.heatLaw (ref C) 1=gibbs (V C) from physical_heat_target C]
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hK := oldKL C h0 hm hist j
  have hj : n C≤C.k := (Nat.sub_le _ _).trans (show C.H≤C.k from Nat.div_le_self _ _)
  refine ⟨?_,?_,VisitGainTimeTableMaximumFinite.fin C j Λ ν hK⟩
  · unfold sourcePhaseEntropy
    rwa [pastKernel_eq_frozenPhase]
  · cases j with
    | zero => exact V0106SeedEntropy.seed_preNoise_finite C hj (θ C) h0 hm (pastLengths 0 hist)
    | succ j => exact V0903QuantitativeRefreshActual.finite C hist j

/-- The actual Fejér scale, without importing the analytic gain-time
theorem which happens to mention this same pure expression. -/
def alpha (C : Data d) : ℝ := (Real.sqrt (order (gridN C.p) : ℝ))⁻¹

theorem alpha_dyadic (C : Data d) : alpha C=((2:ℝ)^C.p)⁻¹ := by
  unfold alpha
  rw [order_gridN C.p C.p1,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_sq (by positivity)]

theorem alpha_pos (C : Data d) : 0<alpha C := by rw [alpha_dyadic]; positivity

theorem alpha_small (C : Data d) : (alpha C)^2*33≤1/262144 := by
  have hA : 16≤C.A := by have := C.hA; omega
  have hs : 1≤C.s := by
    have hk := C.k16
    by_contra! hc
    have h : C.s=0 := by omega
    simp [Data.k,h] at hk
  have hp : 16≤C.p := hA.trans (by
    change C.A≤C.s*C.A
    simpa only [one_mul] using Nat.mul_le_mul_right C.A hs)
  have hh : (2:ℕ)^16≤2^C.p := Nat.pow_le_pow_right (by decide) hp
  have hR : (65536:ℝ)≤(2:ℝ)^C.p := by exact_mod_cast hh
  have hp0 : (0:ℝ)<2^C.p := by positivity
  rw [alpha_dyadic,inv_pow,inv_mul_eq_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp0) (by norm_num : (0:ℝ)<262144)).2
  nlinarith only [sq_le_sq₀ (show (0:ℝ)≤65536 by norm_num) hp0.le |>.2 hR]

def functional (C : Data d) : ∀ j : ℕ,(Fin j→ℝ)→ℝ :=
  VisitSharpPhysicalHistory.sharp C.frame (n C) (θ C) C.L (V C) (alpha C)

theorem comparisons (C : Data d) (h0 : C.U 0=0) (hm : ∀x,C.U 0≤C.U x) :
    (∀ j,Measurable (functional C j)) ∧
    ∀ j k,(∀r : Fin j,k r∈Ico (1/32:ℝ) (1/16)) →
      let K := sourceMomentumEntropy C.frame (n C) (θ C) j (gibbs (V C)) k
      let R := sourceRegularizer C.frame (n C) (θ C) (V C) (1/32) j k
      let HX := sourcePositionEntropy C.frame (n C) (θ C) j (gibbs (V C)) k
      (K+R)/4≤functional C j k-HX ∧ functional C j k-HX≤2*(K+R) := by
  let W := scaledPotential C.U C.a
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  obtain ⟨hV,hIV,_,hVL,_,_⟩ := actual_unit_reference hW hi
    (mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))) hsc
  let : IsProbabilityMeasure (gibbs (V C)) := gibbs_probability hIV
  let : IsProbabilityMeasure (ref C) := prior_probability C
  have hVG : LipschitzWith 1 (gradient (V C)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm]
    change ‖(InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ (V C) x)-
      (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ (V C) y)‖≤_
    rw [←map_sub,(InnerProductSpace.toDual ℝ (Space d)).symm.norm_map]
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hVL.dist_le_mul x y
  have hseed (k : Fin 0→ℝ) : sourcePhaseEntropy C.frame (n C) (θ C) 0 (gibbs (V C)) k≠⊤ := by
    let hist : ℕ→ℝ×ℝ := fun _=>(0,0)
    have hk : pastLengths 0 hist=k := Subsingleton.elim _ _
    rw [←hk,sourcePhaseEntropy,pastKernel_eq_frozenPhase]
    exact oldKL C h0 hm hist 0
  exact VisitSharpPhysicalHistory.comparisons_of_seed C.frame (n C) (theta_pos C) (ref C) hV
    (physical_heat_target C) hVG (by exact_mod_cast C.pars.2.2) (alpha_small C) hseed

theorem average [Nontrivial (Space d)] (C : Data d) (h0 : C.U 0=0) (hMode : ∀x,C.U 0≤C.U x)
    (hist : ℕ→ℝ×ℝ) (j : ℕ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let F := C.frame
    let n := C.H-1
    let θ := ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    let a := fun s : ℝ=>(pastLengths j hist,s)
    let h' := fun s => appendScalar j (a s)
    let H := fun s=>(sourcePhaseEntropy F n θ (j+1) (gibbs V) (h' s)).toReal
    let R := fun s=>sourceRegularizer F n θ V (1/32) (j+1) (h' s)
    let P := fun s=>VisitCanonicalSharpPair.pair (bracketLaw F n θ C.L)
      (VisitSharpPosition.mark F n θ V) (VisitSharpMomentum.mark F n θ) (j+1) (h' s)
    (∫⁻s,preNoiseEntropy F n θ (ref C) j (a s) ∂lengthScalarLaw)≠⊤ →
    Integrable P lengthScalarLaw ∧ Integrable (fun s=>functional C (j+1) (h' s)) lengthScalarLaw ∧
      (∫s,functional C (j+1) (h' s) ∂lengthScalarLaw)=
        ScoreAlgebra.sharp (∫s,H s ∂lengthScalarLaw) (∫s,R s ∂lengthScalarLaw)
          (alpha C) (∫s,P s ∂lengthScalarLaw) := by
  intro F n θ V a h' H R P hf
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let ν := gibbs V
  let : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (gibbs (J (scaledPotential C.U C.a)))
    rw [←physical_heat_target C]
    exact HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let X := fun s=>sourcePositionEntropy F n θ (j+1) ν (h' s)
  let K := fun s=>sourceMomentumEntropy F n θ (j+1) ν (h' s)
  have hθ : 0<θ := theta_pos C
  have hc := comparisons C h0 hMode
  have hhM : Measurable h' := (appendScalar_measurePreserving j).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hm := (hc.1 (j+1)).comp hhM
  obtain ⟨hiR,hiH,_⟩ := V0106SourceHeat.averaged C n hθ.le hist j hf
  apply V0106SharpLinear.average lengthScalarLaw (alpha_pos C).ne' H X K R P hiH hiR
    hm.aestronglyMeasurable
  have hAM : Measurable (fun s=>preNoiseEntropy F n θ (ref C) j (a s)) := (preNoiseEntropy_measurable F n θ (ref C) j).comp
    (measurable_const.prodMk (measurable_id : Measurable (id : ℝ→ℝ)))
  filter_upwards [V0903QuantitativeRefreshLengths.fresh_scalar_supported,ae_lt_top hAM hf] with s hs ha
  have hsupp (i : Fin (j+1)) : appendScalar j (a s) i ∈ Ico (1/32:ℝ) (1/16) := by
    induction i using Fin.lastCases with
    | last => simpa only [appendScalar, Fin.snoc_last, a] using hs
    | cast i =>
      simpa only [appendScalar, Fin.snoc_castSucc, a, pastLengths, PhysicalLengthReplay.observedLengths] using
        (sampleLength_mem_Ico (hist i).1 (hist i).2)
  have hHeat := V0106SourceHeat.retained C n hθ.le hist j hs ha
  have hl := hc.2 (j+1) (appendScalar j (a s)) hsupp
  let Q := pastKernel F n θ (j+1) (appendScalar j (a s))
  let : IsProbabilityMeasure Q := (pastKernel_markov F n θ (j+1)).isProbabilityMeasure _
  have hK : 0≤K s := by
    change 0≤(klDiv Q (ν.prod (stdGaussian (Space d)))).toReal-(klDiv Q.fst ν).toReal
    rw [←(phase_conditional_entropy_eq Q ν (stdGaussian (Space d)) hHeat.1.ne).2.2]
    exact ENNReal.toReal_nonneg
  refine ⟨ENNReal.toReal_nonneg,hK,hHeat.2.1,?_,hl⟩
  unfold H X K sourceMomentumEntropy
  ring


end
end ColdStartV13.V0106IndependentNativeStock

#assert_standard_axioms ColdStartV13.V0106IndependentNativeStock.oldKL
#assert_standard_axioms ColdStartV13.V0106IndependentNativeStock.finite_rows
#assert_standard_axioms ColdStartV13.V0106IndependentNativeStock.comparisons
#assert_standard_axioms ColdStartV13.V0106IndependentNativeStock.average
#print axioms ColdStartV13.V0106IndependentNativeStock.oldKL
#print axioms ColdStartV13.V0106IndependentNativeStock.finite_rows
#print axioms ColdStartV13.V0106IndependentNativeStock.comparisons
#print axioms ColdStartV13.V0106IndependentNativeStock.average
