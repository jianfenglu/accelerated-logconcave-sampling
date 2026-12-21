import ColdStartV13.V0808CanonicalOldLikelihood
import ColdStartV13.V0808MixedLowerPhaseOperatorGrowth

/-! Uniform precision constants on the actual whitened prior. The
literal before-noise source is fixed; its one positive-mass ball
works simultaneously at all physical p≥10. -/
namespace ColdStartV13.V0808MixedLowerNativePhaseWindow
open Set MeasureTheory WithLp
open scoped NNReal ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (latentWhite)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.V0808CanonicalOldLikelihood (noise whiteLinear)
open ColdStartV13.HeatTail (ballMass exists_ballMass_pos)
open ColdStartV13.V0808MixedLowerPhaseSpatialGrowth (L)
open ColdStartV13.V0808MixedLowerPhaseOperatorGrowth (UniformNorm)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X × X
local notation "P" => Joint X

def floorNoise (ξ : ℝ) : ℝ := √(1-1/(1+ξ))

theorem floor_pos {ξ : ℝ} (hξ : 0<ξ) : 0<floorNoise ξ := by
  unfold floorNoise
  apply Real.sqrt_pos.mpr
  apply sub_pos.mpr
  exact (div_lt_one (by positivity : 0<1+ξ)).2 (by linarith)

theorem floor_le {ξ p : ℝ} (hξ : 0<ξ) (hp : 10≤p) :
    floorNoise ξ≤noise ξ p := by
  unfold floorNoise noise
  apply Real.sqrt_le_sqrt
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right (precisionGain_bounds hp).2.2 (by positivity)) 1

theorem precision_bounded {p : ℝ} (hp : 10≤p) : 0≤precisionGain p ∧ precisionGain p≤1 := by
  have h := precisionGain_bounds hp
  exact ⟨h.1.le,(sq_le_sq₀ h.1.le zero_le_one).1 (by simpa using h.2.2)⟩

private theorem norm_to_pair (x y : X) : ‖(WithLp.toLp 2 (x,y) : P)‖≤‖x‖+‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖^2+‖y‖^2≤(‖x‖+‖y‖)^2
  nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

def latentPrior (μ : Measure Z) (b ξ p : ℝ) : Measure P :=
  μ.map (latentWhite b ξ (precisionGain p) (noise ξ p))

theorem latent_measurable (b ξ p : ℝ) :
    Measurable (latentWhite (E:=X) b ξ (precisionGain p) (noise ξ p)) :=
  (WithLp.measurable_toLp 2 _).comp (by fun_prop)

theorem latent_prob (μ : Measure Z) [IsProbabilityMeasure μ] (b ξ p : ℝ) :
    IsProbabilityMeasure (latentPrior μ b ξ p) :=
  (Measure.isProbabilityMeasure_map_iff (latent_measurable (d:=d) b ξ p).aemeasurable).mpr inferInstance

theorem latent_bound (b : ℝ) {ξ p : ℝ} (hξ : 0<ξ) (hp : 10≤p) (z : Z) :
    ‖latentWhite b ξ (precisionGain p) (noise ξ p) z‖ ≤
      (|b⁻¹|+(floorNoise ξ)⁻¹*(√(1+ξ))⁻¹)*‖z‖ := by
  let η := noise ξ p
  let β := precisionGain p
  have hη := (floor_pos hξ).trans_le (floor_le hξ hp)
  have hInv := (inv_le_inv₀ hη (floor_pos hξ)).2 (floor_le hξ hp)
  obtain ⟨hβ,hβ'⟩ := precision_bounded hp
  have hg : 0≤(√(1+ξ))⁻¹ := by positivity
  have hCoef : |η⁻¹*β*(√(1+ξ))⁻¹|≤(floorNoise ξ)⁻¹*(√(1+ξ))⁻¹ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) hβ) hg)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (inv_nonneg.mpr hη.le) hβ').trans hInv) hg
  unfold latentWhite
  refine (norm_to_pair _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ |b⁻¹| * ‖z‖ + ((floorNoise ξ)⁻¹ * (√(1+ξ))⁻¹) * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
      (mul_le_mul hCoef (norm_snd_le z) (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (floor_pos hξ).le) hg))
    _=_ := by ring

theorem whitener_bound (b : ℝ) {ξ p : ℝ} (hξ : 0<ξ) (hp : 10≤p) :
    ‖whiteLinear (d:=d) b (noise ξ p)⁻¹‖≤ |b⁻¹|+(floorNoise ξ)⁻¹ := by
  let η := noise ξ p
  have hη := (floor_pos hξ).trans_le (floor_le hξ hp)
  have hInv := (inv_le_inv₀ hη (floor_pos hξ)).2 (floor_le hξ hp)
  apply (whiteLinear b η⁻¹).opNorm_le_bound
    (add_nonneg (abs_nonneg b⁻¹) (inv_nonneg.mpr (floor_pos hξ).le))
  intro z
  change ‖(WithLp.toLp 2 (b⁻¹ • z.ofLp.1, η⁻¹ • z.ofLp.2) : P)‖≤_
  refine (norm_to_pair _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
  have hx : ‖z.ofLp.1‖≤‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.ofLp.1‖^2≤‖z.ofLp.1‖^2+‖z.ofLp.2‖^2
    exact le_add_of_nonneg_right (sq_nonneg ‖z.ofLp.2‖)
  have hy : ‖z.ofLp.2‖≤‖z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.ofLp.2‖^2≤‖z.ofLp.1‖^2+‖z.ofLp.2‖^2
    exact le_add_of_nonneg_left (sq_nonneg ‖z.ofLp.1‖)
  calc
    _ ≤ |b⁻¹| * ‖z‖ + (floorNoise ξ)⁻¹ * ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul hInv hy (norm_nonneg _) (inv_nonneg.mpr (floor_pos hξ).le))
    _=_ := by ring

theorem shared_ball (μ : Measure Z) [IsProbabilityMeasure μ] (b : ℝ) {ξ : ℝ} (hξ : 0<ξ) :
    ∃ R m : ℝ,0≤R ∧ 0<m ∧ ∀ p≥10,m≤ballMass (latentPrior μ b ξ p) R := by
  obtain ⟨r,hr,hm⟩ := exists_ballMass_pos μ
  let K := |b⁻¹|+(floorNoise ξ)⁻¹*(√(1+ξ))⁻¹
  have hK : 0≤K :=
    add_nonneg (abs_nonneg b⁻¹)
      (mul_nonneg (inv_nonneg.mpr (floor_pos hξ).le)
        (inv_nonneg.mpr (Real.sqrt_nonneg (1+ξ))))
  refine ⟨K*r,ballMass μ r,mul_nonneg hK hr,hm,fun p hp=>?_⟩
  let f := latentWhite (E:=X) b ξ (precisionGain p) (noise ξ p)
  have hF : Measurable f := latent_measurable b ξ p
  have hs : Metric.closedBall (0:Z) r⊆f ⁻¹' Metric.closedBall (0:P) (K*r) := by
    intro z hz
    change f z∈Metric.closedBall (0:P) (K*r)
    rw [Metric.mem_closedBall,dist_zero_right] at hz ⊢
    exact (latent_bound b hξ hp z).trans (mul_le_mul_of_nonneg_left hz hK)
  unfold ballMass latentPrior Measure.real
  rw [Measure.map_apply hF Metric.isClosed_closedBall.measurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hs)

set_option synthInstance.maxSize 1024 in
set_option maxSynthPendingDepth 16 in
/-- Fixed physical phase before noise; the second and third whitened
log jets share a single pair of polynomial bounds throughout the
whole legal precision range (hence on each original lower window). -/
theorem actual (μ : Measure Z) [IsProbabilityMeasure μ] (b : ℝ) {ξ : ℝ} (hξ : 0<ξ) :
    let ν := fun p : {p : ℝ // 10≤p}=>latentPrior μ b ξ p.1
    UniformNorm (fun p=>fderiv ℝ (fderiv ℝ (L (ν p)))) ∧
      UniformNorm (B:=P→L[ℝ](P→L[ℝ](P→L[ℝ]ℝ)))
        (fun p (x : P)=>fderiv ℝ (fderiv ℝ (fderiv ℝ (L (ν p)))) x) := by
  intro ν
  obtain ⟨R,m,hR,hm,hB⟩ := shared_ball μ b hξ
  have hp : ∀ p,IsProbabilityMeasure (ν p) := fun p=>latent_prob μ b ξ p.1
  have hBall : ∀ p,m≤ballMass (ν p) R := fun p=>hB p.1 p.2
  let e := stdOrthonormalBasis ℝ P
  exact ⟨V0808MixedLowerPhaseOperatorGrowth.second e ν hp hR hm hBall,
    V0808MixedLowerPhaseOperatorGrowth.third e ν hp hR hm hBall⟩

end
end ColdStartV13.V0808MixedLowerNativePhaseWindow
#assert_standard_axioms ColdStartV13.V0808MixedLowerNativePhaseWindow.shared_ball
#assert_standard_axioms ColdStartV13.V0808MixedLowerNativePhaseWindow.actual
#print axioms ColdStartV13.V0808MixedLowerNativePhaseWindow.actual
