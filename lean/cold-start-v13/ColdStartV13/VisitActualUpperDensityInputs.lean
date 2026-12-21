import ColdStartV13.VisitActualGaussianScoreEnvelope
import ColdStartV13.VisitPositionMixedScore
namespace ColdStartV13.VisitActualUpperDensityInputs
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity actual_gaussian_score_envelope)
open ColdStartV13.VisitRetainedPositionScore (derivativeEnvelope)
open scoped ENNReal ContDiff Topology
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Γ" => stdGaussian X

theorem local_polynomial (D : ℝ) (hD : 0≤D) (n : ℕ) (x y o : X)
    (hy : y ∈ Metric.ball x 1) :
    D*(1+‖(y,o)‖)^n ≤ (D*(2+‖x‖)^n)*(1+‖o‖)^n := by
  have hy₀ := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at hy₀
  have hyA : ‖y‖ ≤ ‖y-x‖+‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hy₁ : ‖y‖ ≤ 1+‖x‖ := by linarith
  have hyz : ‖(y,o)‖ ≤ (1+‖x‖)+‖o‖ := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨hy₁.trans (le_add_of_nonneg_right (norm_nonneg _)),le_add_of_nonneg_left (by positivity)⟩
  have hh : 1+‖(y,o)‖ ≤ (2+‖x‖)*(1+‖o‖) := by
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg o),norm_nonneg o]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) hD
  rw [mul_pow] at h
  exact h.trans_eq (by ring)

theorem actual_upper_density_inputs (U : X → X → ℝ) (hU : ContDiff ℝ 2 (Function.uncurry U))
    (R : X → ℝ) (hR : Continuous R) (hRpos : ∀ x, 0<R x)
    (q : S → ℝ≥0∞) (hDen : ∀ z, q z = ENNReal.ofReal (R z.1*(stdDensity z.2*exp (U z.1 z.2))))
    {b C : ℝ} (hb : 0<b) (hC : 0≤C)
    (hTail : ∀ᵐ y ∂(volume : Measure X).prod volume, q y≤ENNReal.ofReal (C*exp (-b*‖y‖^2)))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (hScore : ∀ z, ‖fderiv ℝ (Function.uncurry U) z‖ ≤ D*(1+‖z‖)^n) :
    (∀ x, ∃ a>0, ∃ C₀≥0, ∀ o, stdDensity o*exp (U x o) ≤ C₀*exp (-a*‖o‖^2)) ∧
    (∀ t>0, ∀ x o, derivativeEnvelope Γ U t o x) := by
  let F := Function.uncurry U
  let K := fun z : S => R z.1*(stdDensity z.2 * exp (U z.1 z.2))
  let B := fun z : S => C*exp (-b*‖z‖^2)
  have hK : Continuous K := (hR.comp continuous_fst).mul <|
    (show Continuous (fun z : S => stdDensity z.2) by unfold stdDensity; fun_prop).mul (Real.continuous_exp.comp hU.continuous)
  have hB : Continuous B := by unfold B; fun_prop
  have hKBae : K ≤ᵐ[(volume : Measure X).prod volume] B := by
    filter_upwards [hTail] with z hz
    rw [hDen z] at hz
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hz
  have hKeq : (fun z => max (K z) (B z)) = B :=
    Measure.eq_of_ae_eq (hKBae.mono fun _ hk => max_eq_right hk) (hK.max hB) hB
  have hKB (z : S) : K z ≤ B z := max_eq_right_iff.mp (congrFun hKeq z)
  let window (x : X) := {y | R x/2 < R y} ∩ Metric.ball x 1
  have hWin (x : X) : window x ∈ 𝓝 x := inter_mem
    ((isOpen_lt continuous_const hR).mem_nhds (show R x/2<R x by linarith [hRpos x]))
    (Metric.ball_mem_nhds _ zero_lt_one)
  have hLocal (x y : X) (hy : y∈window x) (o : X) :
      stdDensity o*exp (U y o) ≤ (C/(R x/2))*exp (-b*‖o‖^2) := by
    have hR0 : 0 < R x/2 := by positivity [hRpos x]
    have hd : 0≤stdDensity o := by unfold stdDensity; positivity
    have h1 := (mul_le_mul_of_nonneg_right hy.1.le (mul_nonneg hd (exp_nonneg (U y o)))).trans (hKB (y,o))
    have h2 : B (y,o) ≤ C*exp (-b*‖o‖^2) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (y,o)) 2) hb.le]
    have h3 := h1.trans h2
    calc
      _ ≤ (C*exp (-b*‖o‖^2))/(R x/2) := (le_div_iff₀ hR0).2 (by simpa only [mul_comm (R x/2)] using h3)
      _ = _ := by ring
  refine ⟨fun x => ⟨b,hb,C/(R x/2),div_nonneg hC (by linarith [hRpos x]),hLocal x x (mem_of_mem_nhds (hWin x))⟩,?_⟩
  intro t ht x o
  let P := VisitRelativeScoreSlots.left (M:=X) (P:=X)
  have hEq (x' y : X) : fderiv ℝ (fun z => U z y) x' = (fderiv ℝ F (x',y)).comp P := by
    have hp : HasFDerivAt (fun z : X => (z,y)) P x' :=
      (hasFDerivAt_id x').prodMk (hasFDerivAt_const y x')
    exact (((hU.differentiable (by decide) (x',y)).hasFDerivAt).comp x' hp).fderiv
  have hDm : Continuous (fun y => fderiv ℝ (fun z => U z y) x) := by
    simp_rw [hEq]
    exact (((hU.fderiv_right (m:=1) (by norm_num)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)
  refine actual_gaussian_score_envelope U x o ht (hWin x) hb
    (div_nonneg hC (by linarith [hRpos x])) (D:=‖P‖*(D*(2+‖x‖)^n)) (by positivity)
    n (fun x' _ => (hU.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    hDm.aestronglyMeasurable (hLocal x) ?_
  intro y hy z
  rw [hEq]
  have h := mul_le_mul_of_nonneg_right ((hScore (y,z)).trans (local_polynomial D hD n x y z hy.2)) (norm_nonneg P)
  exact ((fderiv ℝ F (y,z)).opNorm_comp_le P).trans (h.trans_eq (by ring))

end
end ColdStartV13.VisitActualUpperDensityInputs
