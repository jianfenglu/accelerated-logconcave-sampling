import ColdStartV13.VisitComplementCoordinates
import ColdStartV13.VisitObservedPhaseDensityEnvelope
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity

/-! The independently standardized complement has its exact positive
Gaussian density on its own Euclidean subspace, not on the ambient
array. Combining it with the true observed position/momentum density
produces the native split-array density and its score bound. -/
namespace ColdStartV13.VisitComplementDensity
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
open scoped ENNReal
set_option maxHeartbeats 1500000

noncomputable section

variable {X E F : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

def stdDensity (x : E) : ℝ :=
  ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E * Real.exp (-‖x‖^2/2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stdDensity_pos (x : E) : 0 < stdDensity x := by
  unfold stdDensity
  exact mul_pos (by positivity [Real.pi_pos]) (Real.exp_pos _)

theorem stdGaussian_eq_densityLaw :
    stdGaussian E = densityLaw volume (stdDensity (E:=E)) := by
  simpa [densityLaw, stdDensity] using
    (map_sqrt_smul_stdGaussian_eq_withDensity (E:=E) 1 zero_lt_one)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stdDensity_contDiff : ContDiff ℝ 2 (stdDensity (E:=E)) := by
  unfold stdDensity
  have hQ : ContDiff ℝ 2 (fun x : E => -(1/2:ℝ)*‖x‖^2) := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf : (fun x : E => -‖x‖^2/2) = (fun x => -(1/2:ℝ)*‖x‖^2) := funext (fun _ => by ring)
  rw [show (fun x : E => _ * Real.exp (-‖x‖^2/2)) = _ from congrArg (fun q : E → ℝ => fun x =>
    ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E * Real.exp (q x)) hf]
  exact contDiff_const.mul hQ.exp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stdDensity_gradient_ratio (x : E) :
    ‖fderiv ℝ stdDensity x‖ ≤ ‖x‖*stdDensity x := by
  have hQ : HasFDerivAt (fun y : E => -‖y‖^2/2) (-(innerSL ℝ x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/2:ℝ))) using 1
    · funext y; ring
    · ext y; simp [innerSL_apply_apply]
  let C : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
  have hD : fderiv ℝ stdDensity x = stdDensity x • (-(innerSL ℝ x)) := by
    change fderiv ℝ (fun y : E => C*Real.exp (-‖y‖^2/2)) x = _
    rw [show stdDensity x = C * Real.exp (-‖x‖^2/2) from rfl, ← smul_smul]
    exact (hQ.exp.const_mul C).fderiv
  rw [hD,norm_smul,Real.norm_of_nonneg (stdDensity_pos x).le,norm_neg,innerSL_apply_norm]
  exact le_of_eq (mul_comm _ _)

def pairDensity (p : X → ℝ) (x : X×E) : ℝ := p x.1 * stdDensity x.2

theorem densityLaw_prod_stdGaussian (p : X → ℝ) (hp : Measurable p) (hP : ∀ x, 0 ≤ p x) :
    (densityLaw volume p).prod (stdGaussian E) =
      densityLaw ((volume : Measure X).prod (volume : Measure E)) (pairDensity p) := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  rw [prod_withDensity hp.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
  exact withDensity_congr_ae (ae_of_all _ (fun z => (ENNReal.ofReal_mul (hP z.1)).symm))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairDensity_contDiff (p : X → ℝ) (hP : ContDiff ℝ 2 p) :
    ContDiff ℝ 2 (pairDensity (E:=E) p) :=
  (hP.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairDensity_gradient_ratio (p : X → ℝ) (hp : Differentiable ℝ p)
    (hP : ∀ x, 0 ≤ p x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x) (z : X×E) :
    ‖fderiv ℝ (pairDensity p) z‖ ≤ (C+1)*(1+‖z‖)*pairDensity p z := by
  let L := ContinuousLinearMap.fst ℝ X E
  let R := ContinuousLinearMap.snd ℝ X E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.1‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _)
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _)
  have hd := (((hp z.1).hasFDerivAt.comp z L.hasFDerivAt).mul
    (((stdDensity_contDiff (E:=E)).differentiable (by norm_num) z.2).hasFDerivAt.comp z R.hasFDerivAt)).fderiv
  change fderiv ℝ (pairDensity p) z = p z.1 • ((fderiv ℝ stdDensity z.2).comp R) +
    stdDensity z.2 • ((fderiv ℝ p z.1).comp L) at hd
  have hG := (stdDensity_pos z.2).le
  have h1 : ‖(fderiv ℝ stdDensity z.2).comp R‖ ≤ ‖z.2‖*stdDensity z.2 :=
    ((fderiv ℝ stdDensity z.2).opNorm_comp_le R).trans
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans
      (by simpa using stdDensity_gradient_ratio z.2))
  have h2 : ‖(fderiv ℝ p z.1).comp L‖ ≤ C*(1+‖z.1‖)*p z.1 :=
    ((fderiv ℝ p z.1).opNorm_comp_le L).trans
      ((mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans (by simpa using h z.1))
  have smulBound (a : ℝ) (M : X×E →L[ℝ] ℝ) : ‖a • M‖ ≤ ‖a‖*‖M‖ := by
    apply (a • M).opNorm_le_bound (by positivity)
    intro x
    rw [smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg _)
  rw [hd]
  refine (norm_add_le (p z.1 • ((fderiv ℝ stdDensity z.2).comp R))
    (stdDensity z.2 • ((fderiv ℝ p z.1).comp L))).trans ?_
  calc
    _ ≤ p z.1 * ‖(fderiv ℝ stdDensity z.2).comp R‖ +
      stdDensity z.2 * ‖(fderiv ℝ p z.1).comp L‖ := by
      exact add_le_add
        (by simpa only [Real.norm_of_nonneg (hP z.1)] using
          smulBound (p z.1) ((fderiv ℝ stdDensity z.2).comp R))
        (by simpa only [Real.norm_of_nonneg hG] using
          smulBound (stdDensity z.2) ((fderiv ℝ p z.1).comp L))
    _ ≤ p z.1*(‖z.2‖*stdDensity z.2) + stdDensity z.2*(C*(1+‖z.1‖)*p z.1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (hP _)) (mul_le_mul_of_nonneg_left h2 hG)
    _ = (‖z.2‖+C*(1+‖z.1‖))*pairDensity p z := by unfold pairDensity; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hP _) hG)
      have hF : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hS : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      nlinarith only [hF,hS,mul_le_mul_of_nonneg_left hF hC]

omit [MeasurableSpace F] [BorelSpace F] in
/-- Upgrade an observed/read and ambient residual product law to the
actual nonsingular product density in retained/complement coordinates. -/
theorem densityLaw_of_ambient_residual_product
    (Q : F →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ F)
    (m : Measure (X×E)) (p : X → ℝ)
    (hLaw : m = (densityLaw volume p).prod ((stdGaussian E).map (remainder Q)))
    (hp : ContDiff ℝ 2 p) (hP : ∀ x, 0 < p x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x) :
    let D := pairDensity (E:=Complement Q) p
    m.map (Prod.map id (remComp Q hQ)) =
      densityLaw ((volume : Measure X).prod (volume : Measure (Complement Q))) D ∧
    ContDiff ℝ 2 D ∧ (∀ y, 0 < D y) ∧
    (∀ y, ‖fderiv ℝ D y‖ ≤ (C+1)*(1+‖y‖)*D y) := by
  intro D
  refine ⟨?_,pairDensity_contDiff p hp,fun y => mul_pos (hP _) (stdDensity_pos _),
    pairDensity_gradient_ratio p (hp.differentiable (by norm_num)) (fun x => (hP x).le) hC h⟩
  let : SFinite (densityLaw volume p) := by unfold densityLaw; infer_instance
  rw [hLaw,← Measure.map_prod_map _ _ measurable_id (remComp Q hQ).continuous.measurable,
    Measure.map_id,
    Measure.map_map (remComp Q hQ).continuous.measurable (remainder Q).continuous.measurable]
  have he : remComp Q hQ ∘ remainder Q = remComp Q hQ := funext (remComp_remainder Q hQ)
  rw [he, remComp_stdGaussian]
  exact densityLaw_prod_stdGaussian p hp.continuous.measurable (fun x => (hP x).le)

end
end ColdStartV13.VisitComplementDensity
#print axioms ColdStartV13.VisitComplementDensity.stdGaussian_eq_densityLaw
#print axioms ColdStartV13.VisitComplementDensity.stdDensity_gradient_ratio
#print axioms ColdStartV13.VisitComplementDensity.densityLaw_of_ambient_residual_product
