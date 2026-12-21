import ColdStartV13.ScheduledComparisonLaw
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Exact whitening of the source two-noise refreshed position/momentum
phase. In the real product Hilbert coordinates the two noises are one
standard Gaussian; the prior is the literal pre-noise phase, rescaled
without modifying its law or assuming independence of its coordinates. -/
namespace ColdStartV13.VisitJointPhaseWhite
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.ComparisonMomentStep ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.HeatTail
open scoped NNReal
set_option maxHeartbeats 1500000

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Joint (E : Type*) := WithLp 2 (E × E)

theorem stdGaussian_product_toL2 :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) = stdGaussian (Joint E) := by
  let : CompleteSpace (Joint E) := FiniteDimensional.complete ℝ (Joint E)
  let γ := stdGaussian E
  let μ := (γ.prod γ).map (WithLp.toLp 2)
  have hm : Measurable (WithLp.toLp 2 : E×E → Joint E) := WithLp.measurable_toLp 2 _
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [WithLp.prod_inner_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun z : E => Complex.exp (↑⟪z,t.ofLp.1⟫_ℝ * Complex.I))
    (fun z : E => Complex.exp (↑⟪z,t.ofLp.2⟫_ℝ * Complex.I))]
  rw [← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have hNorm : (‖t‖ : ℂ)^2 = (‖t.ofLp.1‖ : ℂ)^2 + (‖t.ofLp.2‖ : ℂ)^2 := by
    exact_mod_cast (WithLp.prod_norm_sq_eq_of_L2 t)
  rw [hNorm]
  congr 1
  ring

def outputWhite (b ξ : ℝ) (z : E×E) : Joint E :=
  WithLp.toLp 2 (b⁻¹ • z.1, (Real.sqrt (1+ξ) / Real.sqrt ξ) • z.2)

def inputWhite (b ξ : ℝ) (z : E×E) : Joint E :=
  WithLp.toLp 2 (b⁻¹ • z.1, (Real.sqrt ξ)⁻¹ • z.2)

omit [FiniteDimensional ℝ E] in
theorem outputWhite_measurable (b ξ : ℝ) : Measurable (outputWhite (E:=E) b ξ) := by
  apply (WithLp.measurable_toLp 2 _).comp
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem inputWhite_measurable (b ξ : ℝ) : Measurable (inputWhite (E:=E) b ξ) := by
  apply (WithLp.measurable_toLp 2 _).comp
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem outputWhite_physical_noises {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ)
    (z : (E×E)×(E×E)) :
    outputWhite b ξ (physicalNoises b ξ z) = inputWhite b ξ z.1 + WithLp.toLp 2 z.2 := by
  unfold outputWhite inputWhite physicalNoises
  rw [← WithLp.toLp_add]
  congr 1
  ext
  · simp [smul_add, smul_smul, hb.ne']
  · change (Real.sqrt (1+ξ) / Real.sqrt ξ) •
      ((Real.sqrt (1+ξ))⁻¹ • (z.1.2 + Real.sqrt ξ • z.2.2)) =
        (Real.sqrt ξ)⁻¹ • z.1.2 + z.2.2
    have hs : 0 < Real.sqrt ξ := Real.sqrt_pos.2 hξ
    have h1 : 0 < Real.sqrt (1+ξ) := Real.sqrt_pos.2 (by positivity)
    rw [smul_smul]
    have hC : Real.sqrt (1+ξ) / Real.sqrt ξ * (Real.sqrt (1+ξ))⁻¹ =
        (Real.sqrt ξ)⁻¹ := by field_simp [hs.ne',h1.ne']
    simp [hC, smul_add, smul_smul, hs.ne']

/-- This is the exact actual two-noise source law after whitening,
not a replacement by a distribution chosen from its covariance. -/
theorem noisyPhase_white_eq_unit_heat (π : Measure (E×E)) [IsProbabilityMeasure π]
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    (noisyPhase π b ξ).map (outputWhite b ξ) = heatLaw (π.map (inputWhite b ξ)) 1 := by
  let γ := (stdGaussian E).prod (stdGaussian E)
  let G := WithLp.toLp 2 (V:=E×E)
  have hG : Measurable G := WithLp.measurable_toLp _ _
  have hp := inputWhite_measurable (E:=E) b ξ
  have hw := outputWhite_measurable (E:=E) b ξ
  obtain ⟨_,hF⟩ := physicalNoises_lipschitz (E:=E) b ξ
  unfold noisyPhase heatLaw
  rw [Measure.map_map hw hF.continuous.measurable, ← stdGaussian_product_toL2 (E:=E),
    Measure.map_prod_map π γ hp hG, Measure.map_map (by fun_prop) (hp.prodMap hG)]
  congr 1
  funext z
  rw [Function.comp_apply, outputWhite_physical_noises hb hξ]
  simp [G]

theorem actual_phase_white_eq_unit_heat {rows d : ℕ} {q L : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ} (hξ : 0 < ξ)
    (history : ℕ → ℝ×ℝ) (j : ℕ) :
    let b := length (history j).1 (history j).2
    let prior := beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b
      (frozenImpulse F depth (history j).1 (history j).2)
    (phaseLaw F depth ξ history (j+1)).map (outputWhite b ξ) =
      heatLaw (prior.map (inputWhite b ξ)) 1 := by
  intro b prior
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j) :=
    (phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩ := frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior := beforeNoiseLaw_probability _ _ b hF
  change (noisyPhase prior b ξ).map (outputWhite b ξ) = _
  exact noisyPhase_white_eq_unit_heat prior (length_pos _ _) hξ

end
end ColdStartV13.VisitJointPhaseWhite
#print axioms ColdStartV13.VisitJointPhaseWhite.stdGaussian_product_toL2
#print axioms ColdStartV13.VisitJointPhaseWhite.noisyPhase_white_eq_unit_heat
#print axioms ColdStartV13.VisitJointPhaseWhite.actual_phase_white_eq_unit_heat
