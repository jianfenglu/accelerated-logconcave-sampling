import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatReverseDual
import ColdStartV13.HeatDissipationEndpoints
import ColdStartV13.BoundedHeatPDE

/-! The reverse-heat L² estimate implies the exact square-root density
exponential test under the actual Gaussian transition joint. -/
namespace ColdStartV13.HeatReverseExpTests
open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.BoundedBackwardHeat ColdStartV13.HeatDissipationEndpoints ColdStartV13.BoundedHeatPDE
open ColdStartV13.HeatReverseDual
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact exponential test of the reverse-heat proof, deduced from
the actual Gaussian L² estimate by genuine Fubini and Cauchy–Schwarz. -/
theorem reverseHeat_exp_test_of_L2 (ρ p : Measure E)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure p] (hp : p ≪ ρ)
    {t : ℝ} (ht : 0 < t) (T : E ≃ E) (hTi : Continuous T.symm) (φ : E →ᵇ ℝ)
    (hL2 : ∫ x, Real.exp (2*hopfLaxAt φ t x)*
        applyHeat (terminalTest T hTi φ) t x^2 ∂ρ ≤ 1) :
    let u := fun z : E×E => Real.sqrt (p.rnDeriv ρ z.1).toReal *
      Real.exp (hopfLaxAt φ t z.1-φ (T.symm z.2))
    Integrable u (heatReferenceJoint ρ t) ∧ ∫ z, u z ∂heatReferenceJoint ρ t ≤ 1 := by
  intro u
  obtain ⟨L,hL⟩ := hopfLax_spatial_lipschitz φ ht
  let A := fun x => Real.sqrt (p.rnDeriv ρ x).toReal
  let G := applyHeat (terminalTest T hTi φ) t
  let B := fun x => Real.exp (hopfLaxAt φ t x)*G x
  have hAm : Measurable A := Real.continuous_sqrt.measurable.comp
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hA0 (x : E) : 0 ≤ A x := Real.sqrt_nonneg _
  have hAsq (x : E) : A x^2 = (p.rnDeriv ρ x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hAL : MemLp A 2 ρ := (memLp_two_iff_integrable_sq_norm hAm.aestronglyMeasurable).mpr <| by
    simp_rw [Real.norm_of_nonneg (hA0 _),hAsq]
    exact Measure.integrable_toReal_rnDeriv
  have hB0 (x : E) : 0 ≤ B x := by
    refine mul_nonneg (Real.exp_pos _).le (integral_nonneg fun z => ?_)
    exact (Real.exp_pos _).le
  have hBg : Continuous B :=
    (Real.continuous_exp.comp hL.continuous).mul (applyHeat_spatial_contDiff _ ht).continuous
  have hBb (x : E) : ‖B x‖ ≤ Real.exp ‖φ‖ * ‖terminalTest T hTi φ‖ := by
    change ‖Real.exp (hopfLaxAt φ t x)*G x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (hopfLax_bounds φ ht x).2)
      (norm_applyHeat_le _ _ _) (norm_nonneg _) (Real.exp_pos _).le
  have hBL : MemLp B 2 ρ := MemLp.of_bound hBg.aestronglyMeasurable _
    (Filter.Eventually.of_forall hBb)
  have hBsq : ∫ x, B x^2 ∂ρ ≤ 1 := by
    refine le_trans (le_of_eq ?_) hL2
    congr 1
    ext x
    change (Real.exp (hopfLaxAt φ t x)*G x)^2 = _
    rw [mul_pow,← Real.exp_nat_mul]
    rfl
  have hAint : ∫ x, A x^2 ∂ρ = 1 := by
    simp_rw [hAsq,Measure.integral_toReal_rnDeriv hp,probReal_univ]
  have hCS : ∫ x, A x*B x ∂ρ ≤ 1 := by
    have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=ρ) (f:=A) (g:=B) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hA0) (Filter.Eventually.of_forall hB0)
      (by simpa only [ENNReal.ofReal_ofNat] using hAL) (by simpa only [ENNReal.ofReal_ofNat] using hBL)
    simp only [Real.rpow_two, hAint, Real.one_rpow,one_mul] at H
    exact H.trans ((Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hBsq (by norm_num)).trans_eq
      (Real.one_rpow _))
  let Γ := ρ.prod (stdGaussian E)
  let Z := fun z : E×E => (z.1,z.1+Real.sqrt t • z.2)
  have hZm : Measurable Z := by unfold Z; fun_prop
  have hum : Measurable u := (hAm.comp measurable_fst).mul
    (((hL.continuous.measurable.comp measurable_fst).sub
      ((φ.continuous.comp hTi).measurable.comp measurable_snd)).exp)
  have hcomp : Integrable (u ∘ Z) Γ := by
    have haa := (hAL.integrable (by norm_num)).comp_fst (stdGaussian E)
    refine (haa.norm.const_mul (Real.exp (2*‖φ‖))).mono'
      (hum.comp hZm).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    change ‖A z.1*Real.exp (hopfLaxAt φ t z.1-φ (T.symm ((Z z).2)))‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx := (hopfLax_bounds φ ht z.1).2
    have hy := (abs_le.mp (φ.norm_coe_le_norm (T.symm ((Z z).2)))).1
    have hz := Real.exp_le_exp.mpr (show hopfLaxAt φ t z.1-φ (T.symm ((Z z).2)) ≤ 2*‖φ‖ by linarith)
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hUi :
      Integrable u (heatReferenceJoint ρ t) :=
    (integrable_map_measure hum.aestronglyMeasurable hZm.aemeasurable).mpr hcomp
  have hfub : (∫ z, u z ∂heatReferenceJoint ρ t) = ∫ x, A x*B x ∂ρ := by
    change (∫ z, u z ∂Γ.map Z) = _
    rw [integral_map hZm.aemeasurable hum.aestronglyMeasurable]
    calc
      _ = ∫ x, ∫ y, (A x*Real.exp (hopfLaxAt φ t x)) *
          (terminalTest T hTi φ) (x+Real.sqrt t • y) ∂stdGaussian E ∂ρ := by
        have he : (∫ z, u (Z z) ∂Γ) = ∫ x, ∫ y, u (Z (x,y)) ∂stdGaussian E ∂ρ :=
          integral_prod _ hcomp
        rw [he]
        congr 1
        ext x
        congr 1
        ext y
        change A x*Real.exp (hopfLaxAt φ t x-φ (T.symm (x+Real.sqrt t • y))) =
          (A x*Real.exp (hopfLaxAt φ t x))*Real.exp (-φ (T.symm (x+Real.sqrt t • y)))
        rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
      _ = _ := by
        congr 1
        ext x
        rw [integral_const_mul]
        change (A x*Real.exp (hopfLaxAt φ t x))*G x = A x*(Real.exp (hopfLaxAt φ t x)*G x)
        rw [mul_assoc]
  exact ⟨hUi,hfub.trans_le hCS⟩

end
end ColdStartV13.HeatReverseExpTests

#assert_standard_axioms ColdStartV13.HeatReverseExpTests.reverseHeat_exp_test_of_L2
#print axioms ColdStartV13.HeatReverseExpTests.reverseHeat_exp_test_of_L2
