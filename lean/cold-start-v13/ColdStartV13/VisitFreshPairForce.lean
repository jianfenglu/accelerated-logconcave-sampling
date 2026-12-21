import ColdStartV13.VisitFreshPairCentering
import ColdStartV13.VisitFreshPairHessian
namespace ColdStartV13.VisitFreshPairForce
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianConvolution ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "Tape" => (E×E)
local notation "P" => (E×(E×E))
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pair_gain_bounds {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1) :
    let R : Tape→L[ℝ]E := r • (g₁ • ContinuousLinearMap.fst ℝ E E+g₂ • ContinuousLinearMap.snd ℝ E E)
    0<noiseScale g₁ g₂ ∧ ‖r*g₁‖≤1 ∧ ‖r*g₂‖≤1 ∧ ‖R‖≤2 := by
  intro R
  have h₁ : ‖g₁‖≤1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg g₂]
  have h₂ : ‖g₂‖≤1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg g₁]
  have h₀ : ‖r‖≤1 := by simpa only [Real.norm_of_nonneg hr.le] using hr1
  have hc (g : ℝ) (h : ‖g‖≤1) (K : Tape→L[ℝ]E) (hK : ‖K‖≤1) : ‖g • K‖≤1 := by
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_mul h hK (by positivity) zero_le_one).trans_eq (one_mul _))
  have hs : 0<noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by unfold gainNorm; rw [Real.sq_sqrt (by positivity)];linarith)
  refine ⟨hs,(norm_mul_le _ _).trans ((mul_le_mul h₀ h₁ (by positivity) zero_le_one).trans_eq (by norm_num)),
    (norm_mul_le _ _).trans ((mul_le_mul h₀ h₂ (by positivity) zero_le_one).trans_eq (by norm_num)),?_⟩
  have ht := (norm_add_le (g₁ • ContinuousLinearMap.fst ℝ E E) (g₂ • ContinuousLinearMap.snd ℝ E E)).trans
    (add_le_add (hc _ h₁ _ (ContinuousLinearMap.norm_fst_le ℝ E E)) (hc _ h₂ _ (ContinuousLinearMap.norm_snd_le ℝ E E)))
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_mul h₀ ht (by positivity) zero_le_one).trans_eq (by norm_num))

theorem actual_pair_force_jets {U : E → ℝ} {κ b r g₁ g₂ : ℝ}
    (hk : 1 ≤ κ) (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) (hg : g₁^2+g₂^2<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (ψ : P→Tape) (z : P) (hψ : DifferentiableAt ℝ ψ z) :
    let F := scaledPotential U b
    let μ := gibbs F
    let s := noiseScale g₁ g₂
    let Q := fun p : P => meanForce μ F (r*s) (p.1+r • (g₁ • (ψ p).1+g₂ • (ψ p).2))
    let Q₀ := fun p : P => meanForce μ F r p.1
    DifferentiableAt ℝ Q z ∧ DifferentiableAt ℝ Q₀ z ∧
      ‖fderiv ℝ Q z‖≤b*(1+2*‖fderiv ℝ ψ z‖) ∧ ‖fderiv ℝ Q₀ z‖≤b := by
  intro F μ s Q Q₀
  let R : Tape→L[ℝ]E := r • (g₁ • ContinuousLinearMap.fst ℝ E E+g₂ • ContinuousLinearMap.snd ℝ E E)
  obtain ⟨hs,_,_,hR⟩ := pair_gain_bounds (E:=E) hr hr1 hg
  have hk' := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨b,hb.le⟩:ℝ≥0)
  have hZ := scaled_integrable hb (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hs1 : s≤1 := (Real.sqrt_le_one).mpr (by nlinarith only [sq_nonneg (gainNorm g₁ g₂)])
  have ht1 : r*s ≤ 1 := (mul_le_mul hr1 hs1 hs.le zero_le_one).trans_eq (by norm_num)
  have hforce (t : ℝ) (ht : 0<t) (ht' : t ≤ 1) :
      Differentiable ℝ (meanForce μ F t) ∧ LipschitzWith (⟨b,hb.le⟩:ℝ≥0) (meanForce μ F t) := by
    have c := SmoothGibbsCurvature.v13_normalized_posterior_curvature hk hb ht ht' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode
    have W := smoothedPotential_contDiff μ ht
    have he : meanForce μ F t = gradient (smoothedPotential μ t) :=
      funext (fun _ => meanForce_eq_gradient_smoothed hF hFL hZ ht _)
    rw [he]
    refine ⟨?_,gradient_lipschitz_of_bounds W (show 0≤b/(κ+b) by positivity) hb.le c.2.1⟩
    exact (toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp
      (W.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiable_one
  let X := ContinuousLinearMap.fst ℝ E Tape
  let c := fun p : P=>p.1+R (ψ p)
  have hc : HasFDerivAt c (X+R.comp (fderiv ℝ ψ z)) z := X.hasFDerivAt.add (R.hasFDerivAt.comp z hψ.hasFDerivAt)
  obtain ⟨h₁,H₁⟩ := hforce (r*s) (mul_pos hr hs) ht1
  obtain ⟨h₂,H₂⟩ := hforce r hr hr1
  have hq := (h₁ (c z)).hasFDerivAt.comp z hc
  have hq₀ := (h₂ z.1).hasFDerivAt.comp z (X.hasFDerivAt (x:=z))
  refine ⟨hq.differentiableAt,hq₀.differentiableAt,?_,?_⟩
  · change ‖fderiv ℝ (meanForce μ F (r*s) ∘ c) z‖ ≤ _
    rw [hq.fderiv]
    have hcx : ‖X+R.comp (fderiv ℝ ψ z)‖ ≤ 1+2*‖fderiv ℝ ψ z‖ := (norm_add_le X (R.comp (fderiv ℝ ψ z))).trans
      (add_le_add (ContinuousLinearMap.norm_fst_le ℝ E Tape) ((R.opNorm_comp_le (fderiv ℝ ψ z)).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ H₁) hcx (norm_nonneg _) hb.le)
  · change ‖fderiv ℝ (meanForce μ F r ∘ Prod.fst) z‖ ≤ _
    rw [hq₀.fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ H₂)
      (ContinuousLinearMap.norm_fst_le ℝ E Tape) (norm_nonneg _) hb.le)).trans_eq (mul_one _)
#print axioms pair_gain_bounds
#print axioms actual_pair_force_jets
end
end ColdStartV13.VisitFreshPairForce