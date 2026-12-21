import ColdStartV13.ClockCorrectedPair
import ColdStartV13.PolynomialMoment

/-! The corrected RN test is quadratic and its first derivative linear
when the genuine local map has bounded first two jets. This controls
the cutoff work without a growth estimate for its second derivative. -/
namespace ColdStartV13.ClockScoreTestGrowth
open MeasureTheory Filter Set
open ColdStartV13.ClockWeightedPair ColdStartV13.ClockCorrectedPair
open ColdStartV13.ClockLagDifferential ColdStartV13.ClockDifferentiatedExpectation
open ColdStartV13.ExponentialSquareMoment ColdStartV13.PolynomialMoment
open scoped ContDiff
noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B]

omit [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] in
theorem rowDivergence_norm_bound {M : B→B→L[ℝ]B} {z : B}
    (hm : DifferentiableAt ℝ M z) (w : B) :
    |rowDivergence M z w|≤‖traceCLM (E:=B)‖*(‖fderiv ℝ M z‖*‖w‖) := by
  let C := ContinuousLinearMap.apply ℝ B w
  have he : fderiv ℝ (fun a => M a w) z = C.comp (fderiv ℝ M z) :=
    ((C.hasFDerivAt).comp z hm.hasFDerivAt).fderiv
  rw [rowDivergence,he]
  refine (trace_abs_bound _).trans (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg (traceCLM (E:=B))))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  change ‖fderiv ℝ M z t w‖≤(‖fderiv ℝ M z‖*‖w‖)*‖t‖
  exact (((fderiv ℝ M z t).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ M z).le_opNorm t) (norm_nonneg w))).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
omit [MeasurableSpace B] [BorelSpace B] in
theorem corrected_test_gradient_bound (Φ : B→B) (V U W : B→ℝ)
    (hΦ : ContDiff ℝ 2 Φ)
    (hInv : ∀ z,(fderiv ℝ Φ z).IsInvertible) (hPos : ∀ z,0<(fderiv ℝ Φ z).det)
    (hV : Differentiable ℝ V) (hU : Differentiable ℝ U) (hW : Differentiable ℝ W)
    {C : ℝ} (hC : 0≤C)
    (hPhi : ∀ z,‖Φ z‖≤C*(1+‖z‖)) (hD : ∀ z,‖fderiv ℝ Φ z‖≤C)
    (hJ : ∀ z,‖inverseFibre Φ z‖≤C) (hDJ : ∀ z,‖fderiv ℝ (inverseFibre Φ) z‖≤C)
    (hU₁ : ∀ z,‖fderiv ℝ U z‖≤C*(1+‖z‖)) (hW₁ : ∀ z,‖fderiv ℝ W z‖≤C*(1+‖z‖)) :
    ∃ B₀ : ℝ,0≤B₀ ∧ ∀ z,‖fderiv ℝ (scoreTest Φ V U W) z‖≤B₀*(1+‖z‖) := by
  let m := inverseFibre Φ
  let P := fun z => fderiv ℝ Φ z
  let H := ‖traceCLM (E:=B)‖
  let C₁ := C*C*(1+C)+C^3+H*C*C
  refine ⟨C₁,by unfold C₁ H; positivity,?_⟩
  intro z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0≤C₁*(1+‖z‖))
  intro d
  have hz := paired_on_image hΦ.contDiffAt (hInv z) (hPos z) (hV z) (hU z) (hW (Φ z)) d
  change pairedScore Φ U W m z (P z d) = _ at hz
  rw [← hz,pairedScore]
  let w := P z d
  have hw : ‖w‖≤C*‖d‖ := ((P z).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _))
  have hφ : 1+‖Φ z‖≤(1+C)*(1+‖z‖) := by
    nlinarith only [hPhi z,norm_nonneg z]
  have h1 : ‖fderiv ℝ W (Φ z) w‖≤C*(1+C)*(1+‖z‖)*(C*‖d‖) := by
    refine ((fderiv ℝ W (Φ z)).le_opNorm w).trans ?_
    refine mul_le_mul ((hW₁ (Φ z)).trans ?_) hw (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hφ hC).trans_eq (by ring)
  have hm : ‖m z w‖≤C*(C*‖d‖) :=
    ((m z).le_opNorm w).trans (mul_le_mul (hJ z) hw (norm_nonneg _) hC)
  have h2 : ‖fderiv ℝ U z (m z w)‖≤C*(1+‖z‖)*(C*(C*‖d‖)) :=
    ((fderiv ℝ U z).le_opNorm _).trans (mul_le_mul (hU₁ z) hm (norm_nonneg _) (by positivity))
  have hMd := inverseFibre_differentiableAt hΦ.contDiffAt (hInv z)
  have h3 : ‖rowDivergence m z w‖≤H*(C*(C*‖d‖)) := by
    rw [Real.norm_eq_abs]
    exact (rowDivergence_norm_bound hMd w).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hDJ z) hw (norm_nonneg _) hC) (ContinuousLinearMap.opNorm_nonneg (traceCLM (E:=B))))
  change ‖fderiv ℝ W (Φ z) w-fderiv ℝ U z (m z w)+rowDivergence m z w‖≤_
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans ?_)
  have hH : 0≤H := ContinuousLinearMap.opNorm_nonneg _
  have hh : H*(C*(C*‖d‖)) ≤ H*(C*(C*‖d‖))*(1+‖z‖) := by
    apply le_mul_of_one_le_right (by positivity)
    linarith [norm_nonneg z]
  have hEq : C₁*(1+‖z‖)*‖d‖ = C*(1+C)*(1+‖z‖)*(C*‖d‖)+
      C*(1+‖z‖)*(C*(C*‖d‖))+H*(C*(C*‖d‖))*(1+‖z‖) := by unfold C₁; ring
  rw [hEq]
  exact add_le_add le_rfl hh

omit [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] [FiniteDimensional ℝ B] in
theorem value_growth_from_gradient {ψ : B→ℝ} (hψ : Differentiable ℝ ψ) {K : ℝ}
    (hK : 0≤K) (hG : ∀ z,‖fderiv ℝ ψ z‖≤K*(1+‖z‖)) (x : B) :
    ‖ψ x‖≤(‖ψ 0‖+K)*(1+‖x‖)^2 := by
  let S := fun t : ℝ => ψ (t • x)
  have hS (t : ℝ) : HasDerivAt S (fderiv ℝ ψ (t • x) x) t := by
    exact ((hψ _).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [one_smul,id_eq] using (hasDerivAt_id t).smul_const x))
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hS t).hasDerivWithinAt)
    (C:=K*(1+‖x‖)*‖x‖)
    (fun t ht => ?_) (by norm_num : (0:ℝ)∈Icc 0 1) (by norm_num : (1:ℝ)∈Icc 0 1)
  · change ‖ψ (1 • x)-ψ (0 • x)‖≤K*(1+‖x‖)*‖x‖*‖(1:ℝ)-0‖ at h
    rw [one_smul,zero_smul,sub_zero,norm_one,mul_one] at h
    have h' := (norm_le_norm_sub_add (ψ x) (ψ 0)).trans (add_le_add h le_rfl)
    refine h'.trans ?_
    nlinarith only [norm_nonneg x, norm_nonneg (ψ 0), hK,
      mul_nonneg (norm_nonneg (ψ 0)) (norm_nonneg x),mul_nonneg hK (norm_nonneg x),
      mul_nonneg (norm_nonneg (ψ 0)) (sq_nonneg ‖x‖)]
  · refine ((fderiv ℝ ψ (t • x)).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    apply (hG (t • x)).trans
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2


omit [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] in
theorem det_contDiff {n : ℕ∞ω} : ContDiff ℝ n (fun A : B→L[ℝ] B => A.det) := by
  classical
  let b := Module.finBasis ℝ B
  have hd (A : B→L[ℝ] B) : A.det = (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hd, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  refine contDiff_const.mul ?_
  let f := fun i (A : B→L[ℝ] B) => LinearMap.toMatrix b b A.toLinearMap (σ i) i
  have hf (i : Fin (Module.finrank ℝ B)) : ContDiff ℝ n (f i) := by
    let L := (b.coord (σ i)).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ B (b i))
    have he : (L : (B→L[ℝ] B)→ℝ) = f i := by
      funext A
      simp only [f,L,LinearMap.toMatrix_apply,← Module.Basis.coord_apply,ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
      rfl
    exact he ▸ L.contDiff
  have h (s : Finset (Fin (Module.finrank ℝ B))) : ContDiff ℝ n (fun A => ∏ i ∈ s, f i A) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c:=(1:ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

omit [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] in
theorem scoreTest_contDiff_two (Φ : B→B) (V U W : B→ℝ)
    (hΦ : ContDiff ℝ 3 Φ) (hU : ContDiff ℝ 2 U) (hW : ContDiff ℝ 2 W)
    (hPos : ∀ z,0<(fderiv ℝ Φ z).det) :
    ContDiff ℝ 2 (scoreTest Φ V U W) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  have hDet : ContDiff ℝ 2 (fun z => (fderiv ℝ Φ z).det) := (det_contDiff (B:=B)).comp hD
  have hLog : ContDiff ℝ 2 (fun z => Real.log ((fderiv ℝ Φ z).det)) :=
    hDet.log (fun z => (hPos z).ne')
  have he : scoreTest Φ V U W = fun z => W (Φ z)-Real.log ((fderiv ℝ Φ z).det)-U z := by
    funext z
    unfold scoreTest defect
    ring
  rw [he]
  exact ((hW.comp (hΦ.of_le (by norm_num))).sub hLog).sub hU


omit [CompleteSpace B] [FiniteDimensional ℝ B] in
/-- Once the genuine skew velocity has the source linear envelope, the
only two cutoff work terms are integrable under its exp-square fibre. -/
theorem score_first_work_integrable {ψ : B→ℝ} {v : B→B} (μ : Measure B) (hμ : HasMoment μ)
    (hψ : ContDiff ℝ 1 ψ) (hv : Continuous v) {C K : ℝ} (_hC : 0≤C) (hK : 0≤K)
    (hvG : ∀ z,‖v z‖≤C*(1+‖z‖)) (hG : ∀ z,‖fderiv ℝ ψ z‖≤K*(1+‖z‖)) :
    Integrable (fun z => ‖ψ z‖*‖v z‖) μ ∧
      Integrable (fun z => ‖fderiv ℝ ψ z‖*‖v z‖) μ := by
  have hD := hψ.continuous_fderiv one_ne_zero
  constructor
  · apply integrable_of_growth hμ ((hψ.continuous.norm).mul hv.norm).aestronglyMeasurable
      (C:=(‖ψ 0‖+K)*C) 3
    filter_upwards with z
    change ‖‖ψ z‖*‖v z‖‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (value_growth_from_gradient (hψ.differentiable one_ne_zero) hK hG z)
      (hvG z) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · apply integrable_of_growth hμ (hD.norm.mul hv.norm).aestronglyMeasurable (C:=K*C) 2
    filter_upwards with z
    change ‖‖fderiv ℝ ψ z‖*‖v z‖‖≤_
    rw [Real.norm_of_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (hG z) (hvG z) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end ColdStartV13.ClockScoreTestGrowth
