import ColdStartV13.WarmClockFibre
import ColdStartV13.ExponentialSquareMoment

/-! Every normalized retained-score fibre at subunit G readout has a
Gaussian exponential-square envelope. Thus the warm-law existence and
second-moment premises in the local clock do not need a tail assumption
on the prior momentum. -/
namespace ColdStartV13.WarmFibreTail
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.WarmClockFibre ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag
open ColdStartV13.ExactLMCMixing ColdStartV13.ClockWeightedDivergence
open ColdStartV13.ExponentialSquareMoment

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem affine_sq_bound (y : E) (c : ℝ) {τ : ℝ} (hτ : 0<τ) (x : E) :
    ‖y+c • x‖^2 ≤ ‖y‖^2+(‖y‖^2*c^2)/τ+(c^2+τ)*‖x‖^2 := by
  have h := norm_add_le y (c • x)
  rw [norm_smul,Real.norm_eq_abs] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hs.trans ?_
  have hj : 0 ≤ (τ*‖x‖-‖y‖*|c|)^2 / τ :=
    div_nonneg (sq_nonneg _) hτ.le
  have he : (τ*‖x‖-‖y‖*|c|)^2 / τ =
      τ*‖x‖^2-2*‖x‖*‖y‖*|c|+‖y‖^2*c^2/τ := by
    field_simp [hτ.ne']
    nlinarith only [sq_abs c]
  rw [he] at hj
  nlinarith only [hj,sq_abs c,mul_nonneg (norm_nonneg x) (norm_nonneg y)]

omit [CompleteSpace E] in
private theorem gaussianHaar_tail {ε : ℝ} (hε : 0<ε) :
    Integrable (fun z : E×E => Real.exp (-ε*(‖z.1‖^2+‖z.2‖^2))) (base E) := by
  have hi := quadratic_integrable (E:=E) (m:=2*ε) (by positivity)
  have he (z : E×E) : Real.exp (-ε*(‖z.1‖^2+‖z.2‖^2)) =
      Real.exp (-quadratic (2*ε) z.1)*Real.exp (-quadratic (2*ε) z.2) := by
    rw [← Real.exp_add]
    congr 1
    unfold quadratic
    ring
  exact (hi.mul_prod hi).congr (Eventually.of_forall fun z => (he z).symm)

set_option maxHeartbeats 1600000 in
theorem warm_normalizer_and_exp_moment (ell : E→ℝ) (hell : Measurable ell) (y : E)
    {c B : ℝ} (hc : c^2<1) (hDom : ∀ x, ell x≤B+‖x‖^2/2) :
    Integrable (fun a => Real.exp (ell (gainRead y c a))) (reference E) ∧
      HasMoment (warm ell y c) := by
  let U := warmPotential ell y c
  let R := referencePotential (E:=E)
  let τ := (1-c^2)/2
  let ε := τ/4
  let B₀ := B+(‖y‖^2+‖y‖^2*c^2/τ)/2
  have hτ : 0<τ := by dsimp [τ]; linarith
  have hε : 0<ε := by dsimp [ε]; positivity
  have hc' : c^2+τ=1-τ := by dsimp [τ]; ring
  have hε₂ : ε≤1/4 := by dsimp [ε,τ]; nlinarith only [sq_nonneg c]
  have hM : Measurable U := by
    unfold U warmPotential referencePotential quadratic gainRead
    fun_prop
  have hExp : Integrable (fun z : E×E => Real.exp (-U z)*Real.exp (ε*‖z‖^2)) (base E) := by
    refine ((gaussianHaar_tail (E:=E) hε).const_mul (Real.exp B₀)).mono'
      ((hM.neg.exp).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity),← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := hDom (gainRead y c z)
    have h2 := affine_sq_bound y c hτ z.2
    have hu : ell (gainRead y c z) ≤ B₀+(c^2+τ)*‖z.2‖^2/2 := by
      have h2' : ‖gainRead y c z‖^2 ≤ ‖y‖^2+(‖y‖^2*c^2)/τ+(c^2+τ)*‖z.2‖^2 := h2
      dsimp only [B₀]
      linarith only [h1,h2']
    rw [hc'] at hu
    have hn : ‖z‖^2≤‖z.1‖^2+‖z.2‖^2 := by
      change (max ‖z.1‖ ‖z.2‖)^2≤_
      rcases le_total ‖z.1‖ ‖z.2‖ with h|h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg ‖z.1‖]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg ‖z.2‖]
    have hD := mul_le_mul_of_nonneg_left hn hε.le
    have hG : (2*ε)*‖z.2‖^2≤(τ/2)*‖z.2‖^2 := by dsimp [ε]; ring_nf; exact le_rfl
    have hW : (2*ε)*‖z.1‖^2≤(1/2)*‖z.1‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hε₂]) (sq_nonneg _)
    unfold U warmPotential referencePotential quadratic
    linarith only [hu,hD,hG,hW]
  have hU : Integrable (fun z : E×E => Real.exp (-U z)) (base E) := by
    refine hExp.mono' hM.neg.exp.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_right (Real.exp_nonneg _)
      (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨hR,hRef⟩ := reference_Gibbs_product (E:=E)
  have hZ : Integrable (fun a => Real.exp (ell (gainRead y c a))) (reference E) := by
    rw [hRef]
    refine (integrable_tilted_iff hR _).2 (hU.congr (Eventually.of_forall fun z => ?_))
    change Real.exp (-U z) = Real.exp (-R z)*Real.exp (ell (gainRead y c z))
    rw [← Real.exp_add]
    congr 1
    unfold U warmPotential R
    ring
  refine ⟨hZ,ε,hε,?_⟩
  rw [(warm_Gibbs_product ell y c hZ).1]
  exact (integrable_tilted_iff hU _).2 hExp

theorem warm_second_moment (ell : E→ℝ) (hell : Measurable ell) (y : E)
    {c B : ℝ} (hc : c^2<1) (hDom : ∀ x, ell x≤B+‖x‖^2/2) :
    Integrable (fun a : E×E => ‖a‖^2) (warm ell y c) := by
  obtain ⟨_,a,ha,hExp⟩ := warm_normalizer_and_exp_moment ell hell y hc hDom
  refine (hExp.const_mul a⁻¹).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hh := (Real.add_one_le_exp (a*‖z‖^2))
  have h1 : a*‖z‖^2 ≤ Real.exp (a*‖z‖^2) := by linarith only [hh]
  simpa only [div_eq_inv_mul] using (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using h1)

end
end ColdStartV13.WarmFibreTail
