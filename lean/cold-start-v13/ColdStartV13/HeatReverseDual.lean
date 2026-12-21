import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatProbabilityTransport
import ColdStartV13.HalfEntropy
import ColdStartV13.QuadraticTransportDuality
import ColdStartV13.HopfLaxGeometry
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Entropy and transport duality in the manuscript's reverse-heat
estimate, separating the precise square-root-weighted exponential
estimate from the dual maximization. The missing analytic input is not
asserted by this module. -/
namespace ColdStartV13.HeatReverseDual
open Set Filter Topology MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.QuadraticTransportDuality ColdStartV13.HeatTail
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Precise Gaussian transition coupling `ρ(dz)γ_t(dy-z)`. -/
def heatReferenceJoint (ρ : Measure E) (t : ℝ) : Measure (E×E) :=
  (ρ.prod (stdGaussian E)).map (fun p => (p.1,p.1+Real.sqrt t • p.2))

theorem heatReferenceJoint_fst (ρ : Measure E) (t : ℝ) :
    (heatReferenceJoint ρ t).fst = ρ := by
  rw [Measure.fst,heatReferenceJoint,Measure.map_map measurable_fst (by fun_prop)]
  change (ρ.prod (stdGaussian E)).fst = ρ
  simp

theorem heatReferenceJoint_snd (ρ : Measure E) (t : ℝ) :
    (heatReferenceJoint ρ t).snd = heatLaw ρ t := by
  rw [Measure.snd,heatReferenceJoint,Measure.map_map measurable_snd (by fun_prop)]
  rfl

instance (ρ : Measure E) [IsProbabilityMeasure ρ] (t : ℝ) :
    IsProbabilityMeasure (heatReferenceJoint ρ t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every bounded continuous dual pair can be dominated by a bounded
Lipschitz test, without any moment loss or mollification. Replace the
second-marginal potential by the sharp quadratic lower envelope. -/
theorem exists_lipschitz_reverse_test {t : ℝ} (ht : 0 < t)
    (f g : E →ᵇ ℝ) (hp : AdmissiblePair f g) :
    ∃ φ : E →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) ∧
      (∀ x, t⁻¹ * g x ≤ hopfLaxAt φ t x) ∧ (∀ y, φ y ≤ t⁻¹*f y) := by
  let c : E →ᵇ ℝ := -(t⁻¹ • g)
  obtain ⟨K,hK⟩ := hopfLax_spatial_lipschitz c ht
  let φ : E →ᵇ ℝ := ⟨⟨fun y => -hopfLaxAt c t y, hK.continuous.neg⟩,2*‖c‖,fun y z => by
    rw [Real.dist_eq]
    obtain ⟨hyL,hyU⟩ := hopfLax_bounds c ht y
    obtain ⟨hzL,hzU⟩ := hopfLax_bounds c ht z
    exact abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hφ (y : E) : φ y = -hopfLaxAt c t y := rfl
  refine ⟨φ,⟨K,hK.neg⟩,fun x => ?_,fun y => ?_⟩
  · unfold hopfLaxAt
    apply le_csInf (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    have hh := hopfLaxAt_le_kernel c ht y x
    change hopfLaxAt c t y ≤ -(t⁻¹*g x)+halfQuadraticCost y x/t at hh
    change t⁻¹*g x ≤ φ y+halfQuadraticCost x y/t
    rw [hφ]
    have he : halfQuadraticCost y x = halfQuadraticCost x y := by
      unfold halfQuadraticCost
      rw [norm_sub_rev]
    rw [he] at hh
    linarith only [hh]
  · rw [hφ,neg_le]
    unfold hopfLaxAt
    apply le_csInf (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    change -(t⁻¹*f y) ≤ -(t⁻¹*g x)+halfQuadraticCost y x/t
    have hh := mul_le_mul_of_nonneg_left (hp x y) (inv_nonneg.mpr ht.le)
    rw [show halfQuadraticCost y x = halfQuadraticCost x y by
      unfold halfQuadraticCost
      rw [norm_sub_rev]]
    rw [mul_sub] at hh
    rw [div_eq_mul_inv,mul_comm (halfQuadraticCost x y)]
    linarith only [hh]

/-- Exact half-entropy-plus-transport conclusion from the manuscript's
single analytic input for each bounded Lipschitz test. The input is the
exponential test bound under the **actual** Gaussian transition joint,
not a premise about the desired Wasserstein cost. -/
theorem reverseHeat_of_exponential_tests (ρ p : Measure E) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure p] (hp2 : MemLp (fun x : E => x) 2 p)
    (hρ2 : MemLp (fun x : E => x) 2 ρ) {t : ℝ} (ht : 0 < t)
    (T : E ≃ E) (hT : Continuous T) (hTi : Continuous T.symm)
    (htransport : Measure.map T ρ = heatLaw ρ t)
    (Q : Measure (E×E)) [IsProbabilityMeasure Q] (hfst : Q.fst = p)
    (hsnd : Q.snd = heatLaw ρ t)
    (hExp : ∀ φ : E →ᵇ ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) →
      let u := fun z : E×E => Real.sqrt (p.rnDeriv ρ z.1).toReal *
        Real.exp (hopfLaxAt φ t z.1 - φ (T.symm z.2))
      Integrable u (heatReferenceJoint ρ t) ∧ ∫ z, u z ∂heatReferenceJoint ρ t ≤ 1) :
    ENNReal.ofReal t⁻¹ * primalHalfW2Sq p ρ + klDiv p ρ/2 ≤ klDiv Q (heatReferenceJoint ρ t) := by
  let R := heatReferenceJoint ρ t
  by_cases hfin : klDiv Q R = ⊤
  · simp [R] at hfin
    rw [hfin]
    exact le_top
  have hfstm := klDiv_map_le Q R (show Measurable (Prod.fst : E×E → E) from measurable_fst)
  change klDiv Q.fst R.fst ≤ klDiv Q R at hfstm
  rw [hfst,heatReferenceJoint_fst] at hfstm
  have hfinp := ne_top_of_le_ne_top hfin hfstm
  let c := (klDiv p ρ).toReal/2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc : ENNReal.ofReal c = klDiv p ρ/2 := by
    rw [show c = (klDiv p ρ).toReal*(1/2) by dsimp [c]; ring,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfinp]
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ from by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num [div_eq_mul_inv]
  have : Nonempty {a : (E →ᵇ ℝ)×(E →ᵇ ℝ) // AdmissiblePair a.1 a.2} :=
    ⟨⟨(0,0),fun x y => by simp [halfQuadraticCost]; positivity⟩⟩
  rw [quadratic_Kantorovich_duality p ρ hp2 hρ2, dualHalfW2Sq, ENNReal.mul_iSup,
    ENNReal.iSup_add]
  refine iSup_le fun a => ?_
  let f := a.1.1
  let g := a.1.2
  obtain ⟨φ,hL,hφg,hφf⟩ := exists_lipschitz_reverse_test ht f g a.2
  let A := fun z : E×E => hopfLaxAt φ t z.1
  let B := fun z : E×E => φ (T.symm z.2)
  obtain ⟨K,hK⟩ := hopfLax_spatial_lipschitz φ ht
  have hAco : Continuous A := hK.continuous.comp continuous_fst
  have hBco : Continuous B := φ.continuous.comp (hTi.comp continuous_snd)
  have hAi : Integrable A Q :=
    Integrable.of_bound hAco.aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall fun z => abs_le.mpr (hopfLax_bounds φ ht z.1))
  have hBi : Integrable B Q :=
    Integrable.of_bound hBco.aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm _)
  obtain ⟨hi,hExp'⟩ := hExp φ hL
  have H := ColdStartV13.half_entropy_test measurable_fst hfst hfinp (hAi.sub hBi) hi hExp'
  have hA : (∫ z, A z ∂Q) = ∫ z, hopfLaxAt φ t z ∂p := by
    rw [← hfst,Measure.fst,integral_map measurable_fst.aemeasurable hK.continuous.aestronglyMeasurable]
  have hB : (∫ z, B z ∂Q) = ∫ z, φ z ∂ρ := by
    have h₁ : (∫ z, B z ∂Q) = ∫ y, φ (T.symm y) ∂Q.snd :=
      (integral_map measurable_snd.aemeasurable
        (φ.continuous.comp hTi).aestronglyMeasurable).symm
    rw [h₁,hsnd,← htransport]
    change (∫ y, (φ ∘ T.symm) y ∂Measure.map T ρ) = _
    rw [integral_map hT.measurable.aemeasurable (φ.continuous.comp hTi).aestronglyMeasurable]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  have hAB : (∫ z, (A-B) z ∂Q) = (∫ z, A z ∂Q) - ∫ z, B z ∂Q := integral_sub hAi hBi
  rw [hAB,hA,hB] at H
  have hφi : Integrable φ ρ :=
    Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall φ.norm_coe_le_norm)
  have hQi : Integrable (hopfLaxAt φ t) p :=
    Integrable.of_bound hK.continuous.aestronglyMeasurable ‖φ‖
      (Filter.Eventually.of_forall fun z => abs_le.mpr (hopfLax_bounds φ ht z))
  have hfi : Integrable f ρ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall f.norm_coe_le_norm)
  have hgi : Integrable g p :=
    Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  have hlow := integral_mono (hgi.const_mul t⁻¹) hQi hφg
  have hupp := integral_mono hφi (hfi.const_mul t⁻¹) hφf
  rw [integral_const_mul] at hlow hupp
  let D := (∫ x, g x ∂p) - ∫ y, f y ∂ρ
  change ENNReal.ofReal t⁻¹ * ENNReal.ofReal D + klDiv p ρ/2 ≤ _
  by_cases hD : 0 ≤ D
  · rw [← hc,← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
      ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr ht.le) hD) hc0]
    refine (ENNReal.ofReal_le_ofReal ?_).trans H
    unfold D c
    rw [mul_sub]
    linarith only [hlow,hupp]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hD),mul_zero,zero_add]
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_right' (by norm_num : (2:ℝ≥0∞)⁻¹ ≤ 1)).trans hfstm

end
end ColdStartV13.HeatReverseDual

#assert_standard_axioms ColdStartV13.HeatReverseDual.heatReferenceJoint_fst
#print axioms ColdStartV13.HeatReverseDual.heatReferenceJoint_fst
#assert_standard_axioms ColdStartV13.HeatReverseDual.heatReferenceJoint_snd
#print axioms ColdStartV13.HeatReverseDual.heatReferenceJoint_snd
#assert_standard_axioms ColdStartV13.HeatReverseDual.exists_lipschitz_reverse_test
#print axioms ColdStartV13.HeatReverseDual.exists_lipschitz_reverse_test
#assert_standard_axioms ColdStartV13.HeatReverseDual.reverseHeat_of_exponential_tests
#print axioms ColdStartV13.HeatReverseDual.reverseHeat_of_exponential_tests
