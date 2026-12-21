import ColdStartV13.V0106PhysicalHeatTarget
import ColdStartV13.KineticActualConditionalContraction
import ColdStartV13.VisitSharpPhysicalHistory
import ColdStartV13.VisitMeanForceManuscriptPressure
import ColdStartV13.KineticActualExtendedDrop
import ColdStartV13.KineticUnitReference
import ColdStartV13.StandardAxiomAudit

/-! The actual functional for the original schedule. Its scale is determined
by the original Fejér order, and its two comparison inequalities and Borel
validity come from the actual normalized seed and physical data. -/
namespace ColdStartV13.V0106EntropyFunctional
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open VisitArrayConditioning ClockScheduledHstarPrice VisitController
open VisitSharpPhysicalHistory Quadrature KineticActualHistoryAveraging KineticActualExtendedDrop
open KineticSourceHistoryParam KineticLengthHistoryLaw RandomLengthDisintegration
open ComparisonEntropySchedule ScheduledComparisonLaw KineticUnitReference
open ModerateInitializationEntropy GibbsCurvature HeatTail V0106NativeSourceEntropy
open VisitImpulseNativeRootAvLog Precision
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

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
  VisitSharpPhysicalHistory.sharp C.frame (C.H-1) (ξ C.A C.k C.κ) C.L
    (J (scaledPotential C.U C.a)) (alpha C)

/-- No history-finiteness, α-smallness, projected-score energy or certificate
assumptions remain in the source sharp sandwich for a normalized instance. -/
theorem comparisons (C : Data d) (h0 : C.U 0=0) (hMode : ∀x,C.U 0≤C.U x) :
    let n := C.H-1
    let θ := ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    (∀ j,Measurable (functional C j)) ∧
    ∀ j k,(∀r : Fin j,k r∈Ico (1/32:ℝ) (1/16)) →
      let K := sourceMomentumEntropy C.frame n θ j (gibbs V) k
      let R := sourceRegularizer C.frame n θ V (1/32) j k
      let HX := sourcePositionEntropy C.frame n θ j (gibbs V) k
      (K+R)/4≤functional C j k-HX ∧ functional C j k-HX≤2*(K+R) := by
  intro n θ V
  let W := scaledPotential C.U C.a
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  obtain ⟨hV,hIV,_,hVL,_,hTarget⟩ := actual_unit_reference hW hi
    (mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))) hsc
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsProbabilityMeasure (ref C) := prior_probability C
  have hVG : LipschitzWith 1 (gradient V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [←(toDual ℝ X).dist_map (gradient V x) (gradient V y),toDual_gradient,toDual_gradient]
    exact hVL.dist_le_mul _ _
  let a' : NNReal := ⟨C.a,C.pars.1.le⟩
  have ha' : 0 < a' := by exact_mod_cast C.pars.1
  have hLip : LipschitzWith 1 (gradient C.U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(toDual ℝ X).symm (fderiv ℝ C.U x) - (toDual ℝ X).symm (fderiv ℝ C.U y)‖ ≤ _
    rw [← map_sub, (toDual ℝ X).symm.norm_map]
    exact C.hlip x y
  obtain ⟨hD,_,_,_,hlo,hhi⟩ := ModerateInitializationBudget.scaled_initial_assumptions C.hU.differentiable_one ha'
    C.hk C.hsc hLip h0 hMode
  have hseed (k : Fin 0→ℝ) : sourcePhaseEntropy C.frame n θ 0 (gibbs V) k ≠ ⊤ :=
    KineticActualConditionalContraction.sourcePhaseEntropy_zero_finite C.frame n θ hW C.pars.1 C.hk
      hlo hhi (physical_heat_target C) k
  exact VisitSharpPhysicalHistory.comparisons_of_seed C.frame n
    (VisitMeanForceManuscriptPressure.parameter_range C).1 (ref C) hV (physical_heat_target C)
    hVG (by exact_mod_cast C.pars.2.2) (alpha_small C) hseed


end
end ColdStartV13.V0106EntropyFunctional

#assert_standard_axioms ColdStartV13.V0106EntropyFunctional.comparisons
#print axioms ColdStartV13.V0106EntropyFunctional.comparisons
