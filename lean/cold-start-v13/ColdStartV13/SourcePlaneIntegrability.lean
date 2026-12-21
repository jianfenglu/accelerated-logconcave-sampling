import ColdStartV13.SourceShiftedPlane
import ColdStartV13.KineticRefreshCurrent
import Mathlib.Analysis.Convex.Continuous

/-! Finite score, entropy, position and conjugate-gap envelopes for the
genuine v13 shifted plane. Square-integrability of the prescribed
slope is the only extra moment premise. -/
namespace ColdStartV13.SourcePlaneIntegrability
open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.SourceShiftedPlane ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.PosteriorFisherEnvelope ColdStartV13.PosteriorEntropyEnvelope
open ColdStartV13.SourceGaussianTails ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open ColdStartV13.ShiftedPlane ColdStartV13.HeatPosteriorUpper ColdStartV13.ScoreAlgebra
open ColdStartV13.KineticRefreshCurrent
open scoped ENNReal RealInnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gibbs_integrable_polynomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : E → ℝ} (hU : Continuous U) (hI : Integrable (fun x => Real.exp (-U x)) volume)
    {C c : ℝ} (hc : 0 < c) (hTop : ∀ x, normalizedDensity U x ≤ C*Real.exp (-c*‖x‖^2))
    {f : E → F} (hf : Continuous f) {D : ℝ} {k : ℕ} (hD : 0 ≤ D)
    (hBound : ∀ x, ‖f x‖ ≤ D*(1+‖x‖)^k) : Integrable f (gibbs U) := by
  have hZ := partition_pos hU hI
  have hC : 0 < C := by
    have h := (density_positive hU hI (0:E)).trans_le (hTop 0)
    simpa using h
  obtain ⟨B,hB,hpoly⟩ := polynomial_absorbed_in_gaussian hc k
  have hCap (x : E) : Real.exp (-U x) ≤ partition U*C*Real.exp (-c*‖x‖^2) := by
    have h := hTop x
    change Real.exp (-U x)/partition U ≤ _ at h
    exact ((div_le_iff₀ hZ).mp h).trans_eq (by ring)
  have hpt (x : E) : ‖Real.exp (-U x) • f x‖ ≤
      ((partition U*C)*D*B)*Real.exp (-(c/2)*‖x‖^2) := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ (partition U*C*Real.exp (-c*‖x‖^2))*(D*(1+‖x‖)^k) :=
        mul_le_mul (hCap x) (hBound x) (norm_nonneg _) (by positivity)
      _ = ((partition U*C)*D)*((1+‖x‖)^k*Real.exp (-c*‖x‖^2)) := by ring
      _ ≤ _ := by
        rw [mul_assoc ((partition U*C)*D)]
        exact mul_le_mul_of_nonneg_left (hpoly ‖x‖ (norm_nonneg _)) (by positivity)
  exact (integrable_tilted_iff hI f).mpr (((gaussian_volume_integrable (E:=E)
    (by positivity : 0<c/2)).const_mul _).mono'
    (hU.neg.rexp.smul hf).aestronglyMeasurable (Eventually.of_forall hpt))

theorem gibbs_position_memLp {U : E → ℝ} (hU : Continuous U)
    (hI : Integrable (fun x => Real.exp (-U x)) volume) (hTail : DensityTail (normalizedDensity U)) :
    MemLp (id : E→E) 2 (gibbs U) := by
  obtain ⟨C,c,D,k,hC,hc,hD,hTop,hRat⟩ := hTail
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  refine gibbs_integrable_polynomial hU hI hc hTop (continuous_norm.pow 2)
    (show 0 ≤ (1:ℝ) by norm_num) (k:=2) (fun x => ?_)
  rw [id_eq,Real.norm_of_nonneg (sq_nonneg _),one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

theorem gibbs_prior_score_memLp {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hI : Integrable (fun x => Real.exp (-U x)) volume) (hTail : DensityTail (normalizedDensity U)) :
    MemLp (gradient U) 2 (gibbs U) := by
  obtain ⟨C,c,D,k,hC,hc,hD,hTop,hRat⟩ := hTail
  have hc' := gradient_continuous_of_C1 hU
  apply (memLp_two_iff_integrable_sq_norm hc'.aestronglyMeasurable).2
  refine gibbs_integrable_polynomial hU.continuous hI hc hTop (hc'.norm.pow 2)
    (sq_nonneg D) (k:=k*2) (fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (prior_score_polynomial_of_density_ratio
    hU.differentiable_one hI hRat x) 2
  rwa [mul_pow,← pow_mul] at h

omit [MeasurableSpace E] [BorelSpace E] in
theorem reference_gradient_envelope {V : E → ℝ} (_hV : ContDiff ℝ 1 V)
    {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V)) (x : E) :
    ‖gradient V x‖ ≤ (‖fderiv ℝ V 0‖+(L:ℝ))*(1+‖x‖) := by
  rw [gradient_norm_eq_fderiv_norm]
  have h := hLip.norm_sub_le x 0
  rw [sub_zero] at h
  have ha := norm_add_le (fderiv ℝ V x-fderiv ℝ V 0) (fderiv ℝ V 0)
  rw [sub_add_cancel] at ha
  nlinarith only [h,ha,norm_nonneg (fderiv ℝ V 0),L.coe_nonneg,
    mul_nonneg (norm_nonneg (fderiv ℝ V 0)) (norm_nonneg x)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem reference_potential_envelope {V : E → ℝ} (hV : ContDiff ℝ 1 V)
    {L : NNReal} (hLip : LipschitzWith L (fderiv ℝ V)) (x : E) :
    ‖V x‖ ≤ (‖V 0‖+‖fderiv ℝ V 0‖+(L:ℝ))*(1+‖x‖)^2 := by
  let K : ℝ := ‖fderiv ℝ V 0‖+(L:ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hc : Convex ℝ (Metric.closedBall (0:E) ‖x‖) := convex_closedBall _ _
  have hB (y : E) (hy : y ∈ Metric.closedBall (0:E) ‖x‖) :
      ‖fderiv ℝ V y‖ ≤ K*(1+‖x‖) := by
    rw [← gradient_norm_eq_fderiv_norm]
    refine (reference_gradient_envelope hV hLip y).trans ?_
    simp only [Metric.mem_closedBall,dist_zero_right] at hy
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hV.differentiable_one y) hB
    (Metric.mem_closedBall_self (norm_nonneg x))
    (by simp : x ∈ Metric.closedBall (0:E) ‖x‖)
  rw [sub_zero] at h
  have ha := norm_add_le (V x-V 0) (V 0)
  rw [sub_add_cancel] at ha
  rw [add_assoc]
  change ‖V x‖ ≤ (‖V 0‖+K)*(1+‖x‖)^2
  have h1 : K*(1+‖x‖)*‖x‖ ≤ K*(1+‖x‖)^2 := by
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hK
  have h2 : ‖V 0‖ ≤ ‖V 0‖*(1+‖x‖)^2 :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x)))
  exact (ha.trans (add_le_add (h.trans h1) h2)).trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] in
theorem conjugate_continuous_of_finite {V : E→ℝ} (hf : ∀ g, finiteConjugate V g) :
    Continuous (conjugate V) := by
  rw [← continuousOn_univ]
  apply ConvexOn.continuousOn isOpen_univ
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  change conjugate V (a • x+b • y) ≤ a*conjugate V x+b*conjugate V y
  apply csSup_le (Set.range_nonempty _)
  rintro z ⟨u,rfl⟩
  have h1 := le_csSup (hf x) (Set.mem_range_self u)
  have h2 := le_csSup (hf y) (Set.mem_range_self u)
  change inner ℝ x u - V u ≤ conjugate V x at h1
  change inner ℝ y u - V u ≤ conjugate V y at h2
  change inner ℝ (a • x+b • y) u - V u ≤ _
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  nlinarith only [h3,show (a+b)*V u=V u by rw [hab,one_mul]]

omit [MeasurableSpace E] [BorelSpace E] in
theorem conjugate_quadratic_envelope {V : E→ℝ} (hV : Continuous V) {m : ℝ}
    (hm : 0 < m) (hSC : StrongConvexOn (univ : Set E) m V) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g, ‖conjugate V g‖ ≤ D*(1+‖g‖^2) := by
  obtain ⟨y,hy⟩ := GibbsMode.exists_strongConvexMode hm hV hSC
  let D : ℝ := |V 0|+|V y|+‖y‖+m⁻¹
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,fun g => ?_⟩
  have hlo := le_csSup (finite_conjugate_of_strong_convex hm hV hSC g)
    (Set.mem_range_self (0:E))
  change inner ℝ g 0-V 0 ≤ conjugate V g at hlo
  rw [inner_zero_right,zero_sub] at hlo
  have hup : conjugate V g ≤ inner ℝ g y-V y+‖g‖^2/m := by
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨x,rfl⟩
    have h := mode_quadratic hSC y hy x
    have cq := quadratic_displacement_bound (show 0 < 2/m by positivity) (-g) (x-y)
    have hh : inner ℝ g (x-y)-m/4*‖x-y‖^2 ≤ ‖g‖^2/m := by
      rw [inner_neg_left,norm_neg] at cq
      field_simp [hm.ne'] at cq ⊢
      nlinarith only [cq]
    rw [inner_sub_right] at hh
    linarith only [h,hh]
  have hn : ‖g‖ ≤ 1+‖g‖^2 := by nlinarith [sq_nonneg (‖g‖-1)]
  have hins := real_inner_le_norm g y
  have hin := mul_le_mul_of_nonneg_right hn (norm_nonneg y)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> dsimp [D] <;> rw [div_eq_mul_inv] at hup <;>
    nlinarith only [hlo,hup,hins,hin,le_abs_self (V 0),neg_le_abs (V y),
      abs_nonneg (V 0),abs_nonneg (V y),norm_nonneg y,inv_nonneg.mpr hm.le,
      mul_nonneg (abs_nonneg (V 0)) (sq_nonneg ‖g‖),
      mul_nonneg (abs_nonneg (V y)) (sq_nonneg ‖g‖),
      mul_nonneg (norm_nonneg y) (sq_nonneg ‖g‖),
      mul_nonneg (inv_nonneg.mpr hm.le) (sq_nonneg ‖g‖)]

end
end ColdStartV13.SourcePlaneIntegrability
