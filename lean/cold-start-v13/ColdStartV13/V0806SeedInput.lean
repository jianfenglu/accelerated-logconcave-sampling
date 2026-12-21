import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.HeatKLCap
import ColdStartV13.KineticUnitReference
import ColdStartV13.V13PosteriorForce
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.StandardAxiomAudit

/-! The incoming step-zero phase is the actual initialized Gaussian product,
not the time-zero readout of a positive-step trajectory. -/
namespace ColdStartV13.V0806SeedInput

open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal
noncomputable section

theorem actual {d : ℕ} (C : Data d) (h : ℕ) (history : ℕ → ℝ × ℝ) :
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history 0
    let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
    klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤ ∧
    (∀ p : ℝ, 10 ≤ p →
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2) = densityLaw (stdGaussian (Joint (Space d))) (fun _ => 1)) := by
  intro ξ Λ ν
  have hSeed : Λ = (stdGaussian (Space d)).prod (stdGaussian (Space d)) := rfl
  constructor
  · let W := scaledPotential C.U C.a
    have hIW : Integrable (fun x => Real.exp (-W x)) volume := scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
        C.hU.continuous C.x₀ C.hmode)
    have hW : Continuous W := by
      change Continuous (fun x : Space d => C.U (Real.sqrt C.a • x))
      exact C.hU.continuous.comp
        (show Continuous (fun x : Space d => Real.sqrt C.a • x) by fun_prop)
    have ha : 0 < C.a * C.κ⁻¹ := mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))
    obtain ⟨hV, hIV, _, hVL, _, hTarget⟩ := KineticUnitReference.actual_unit_reference hW hIW ha
      (ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc)
    let : IsProbabilityMeasure (gibbs (ModerateInitializationEntropy.J W)) := gibbs_probability hIV
    have hStd := ComparisonPositionTail.standard_heat_representation (E := Space d)
    have hMem : MemLp (id : Space d → Space d) 2 (heatLaw (Measure.dirac 0) 1) := by
      rw [hStd]
      exact IsGaussian.memLp_two_id
    have hKL := (HeatKLCap.heat_kl_le_second (Measure.dirac (0 : Space d))
      (zero_lt_one : (0:ℝ) < 1) le_rfl hV hVL hIV hMem).1
    change klDiv Λ ((heatLaw (gibbs W) 1).prod (stdGaussian (Space d))) ≠ ⊤
    rw [hSeed, hTarget, ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left,
      ← hStd]
    exact hKL
  · intro p hp
    have hD : 0 < 1+p := by linarith
    have hβ : (precisionGain p)^2 ≤ 1 := by
      unfold precisionGain
      rw [Real.sq_sqrt (div_nonneg (by linarith) hD.le)]
      exact (div_le_iff₀ hD).2 (by linarith)
    have hσ : (precisionGain p)^2 + (√(1-(precisionGain p)^2))^2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hβ)]
      ring
    rw [hSeed, VisitPostChartInitialPhase.observed hσ, stdGaussian_product_toL2]
    simp [densityLaw]

end
end ColdStartV13.V0806SeedInput

#assert_standard_axioms ColdStartV13.V0806SeedInput.actual
#print axioms ColdStartV13.V0806SeedInput.actual
