import ColdStartV13.GibbsLipschitzTransport
import ColdStartV13.GibbsFourthMoment
import ColdStartV13.GibbsPoincareLowerOnly
import ColdStartV13.SmoothGibbsCurvature
import Mathlib.Analysis.Convex.Deriv

/-!
# Remove the upper-curvature/smoothness restriction from Gibbs T₂

Use the checked Moreau/mollifier approximation with exact lower Hessian
bound and a common Gaussian majorant. Bounded measurable tests, including
the a.e. gradient energy, pass through normalized weighted dominated
convergence. Thus the transport inequality itself needs only continuous
strong convexity and a specified mode.
-/
namespace ColdStartV13.GibbsLowerCurvatureTransport
open Set Filter Topology MeasureTheory InformationTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.GibbsPoincare ColdStartV13.GibbsPoincareLowerOnly
open ColdStartV13.GibbsFourthMoment ColdStartV13.GibbsLipschitzTransport
open ColdStartV13.TransportFromLSI ColdStartV13.TransportOfLipschitzLSI
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open Lean Elab Term Meta in
local elab "checked_smooth_curvature%" proof:ident : term => do
  let mod := `ColdStartV13.SmoothGibbsCurvature
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ proof.getId))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem strongConvex_of_hessian {U : E → ℝ} {m L : ℝ}
    (hU : ContDiff ℝ 2 U) (hH : HessianBounds U m L) :
    StrongConvexOn (univ : Set E) m U := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let v := y-x
  let X (s : ℝ) := x+s • v
  let F (s : ℝ) := U (X s)-m/2*‖X s‖^2
  let G (s : ℝ) := fderiv ℝ U (X s) v-m*⟪X s,v⟫
  let I (s : ℝ) := fderiv ℝ (fderiv ℝ U) (X s) v v-m*‖v‖^2
  have hX (s : ℝ) : HasDerivAt X v s := by
    simpa [X] using ((hasDerivAt_id s).smul_const v).const_add x
  have hF (s : ℝ) : HasDerivAt F (G s) s := by
    have h := ((hU.differentiable (by norm_num) (X s)).hasFDerivAt.comp_hasDerivAt s (hX s)).sub
      ((hX s).norm_sq.const_mul (m/2))
    convert h using 1
    · funext s
      rfl
    · dsimp [G]
      ring
  have hG (s : ℝ) : HasDerivAt G (I s) s := by
    have hD := ((hU.fderiv_right (m := 1) (by norm_num)).differentiable_one (X s)).hasFDerivAt
    have h₁ := ((hD.comp_hasDerivAt s (hX s)).clm_apply (hasDerivAt_const s v))
    have h₂ := (HasDerivAt.inner ℝ (hX s) (hasDerivAt_const s v)).const_mul m
    convert h₁.sub h₂ using 1
    · rfl
    · simp [I]
  have hFc : ConvexOn ℝ univ F := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.mpr (fun s => (hF s).continuousAt)).continuousOn
    (fun s _ => (hF s).hasDerivWithinAt) (fun s _ => (hG s).hasDerivWithinAt)
    (fun s _ => sub_nonneg.mpr (hH (X s) v).1)
  have hh := hFc.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  have he : x+b • v = a • x+b • y := by
    dsimp only [v]
    rw [show a = 1-b by linarith only [hab],sub_smul,one_smul,smul_sub]
    abel
  simpa only [F,X,smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,add_zero,one_smul,
    show x+v=y by simp [v],he] using hh

omit [Nontrivial E] in
private theorem gibbs_integral_bounded_measurable_limit {W B : E → ℝ} {u : ℕ → E → ℝ}
    {w : E → ℝ} (hw : Measurable w) {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M)
    (hW : Continuous W) (hu : ∀ n, Continuous (u n))
    (hle : ∀ n x, B x ≤ u n x) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (W x)))
    (hBI : Integrable (fun x => Real.exp (-B x)) (volume : Measure E))
    (hWI : Integrable (fun x => Real.exp (-W x)) (volume : Measure E)) :
    Tendsto (fun n => ∫ x, w x ∂(gibbs (u n))) atTop (𝓝 (∫ x, w x ∂(gibbs W))) := by
  simp_rw [integral_gibbs_eq_normalized]
  have hn : Tendsto (fun n => ∫ x, Real.exp (-u n x)*w x) atTop
      (𝓝 (∫ x, Real.exp (-W x)*w x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (-B x)*M)
      (fun n => ((hu n).neg.rexp.measurable.mul hw).aestronglyMeasurable) (hBI.mul_const M) ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hle n x))) (hb x) (norm_nonneg _) (Real.exp_nonneg _)
    · exact Filter.Eventually.of_forall fun x => ((Real.continuous_exp.tendsto _).comp (ht x).neg).mul_const _
  have hd : Tendsto (fun n => partition (u n)) atTop (𝓝 (partition W)) := by
    unfold partition
    refine tendsto_integral_of_dominated_convergence (fun x => Real.exp (-B x))
      (fun n => (hu n).neg.rexp.aestronglyMeasurable) hBI ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (neg_le_neg (hle n x))
    · exact Filter.Eventually.of_forall fun x => (Real.continuous_exp.tendsto _).comp (ht x).neg
  exact hn.div hd (partition_pos hW hWI).ne'

/-- Ordinary LSI on all bounded Lipschitz exponential tests for the actual
continuous strongly convex Gibbs reference; no upper Hessian is assumed. -/
theorem gibbs_lowerOnly_lipschitzLSI {W : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hconv : StrongConvexOn Set.univ m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) :
    LipschitzExponentialLSI (gibbs W) m := by
  let B := modeQuadratic m (W x₀) x₀
  have hWint := gibbs_integrable_of_mode hm hconv hW x₀ hmode
  have hBint : Integrable (fun x => Real.exp (-B x)) (volume : Measure E) := by
    have hBconv : StrongConvexOn (univ : Set E) m B := by
      apply (strongConvexOn_iff_convex).mpr
      let T : E →L[ℝ] ℝ := (-m) • innerSL ℝ x₀
      have hl := (T.toLinearMap.convexOn (s := (Set.univ : Set E)) convex_univ).add_const (W x₀+m/2*‖x₀‖^2)
      have he : (fun x => B x-m/2*‖x‖^2) = fun x => T x+(W x₀+m/2*‖x₀‖^2) := by
        funext x
        dsimp [B,modeQuadratic,T]
        rw [norm_sub_sq_real]
        simp only [smul_apply, smul_eq_mul,innerSL_apply_apply,real_inner_comm x x₀]
        ring
      rwa [he]
    apply gibbs_integrable_of_mode hm hBconv (by unfold B modeQuadratic; fun_prop) x₀
    intro x
    dsimp [B,modeQuadratic]
    rw [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨u,L,hu,hH,hL,hB,ht⟩ := smoothApprox_modeQuadratic hm hW hconv x₀ hmode
  have hLSI (n : ℕ) : LipschitzExponentialLSI (gibbs (u n)) m := by
    have hLn : 0 ≤ L n := hm.le.trans (hL n)
    have hI : Integrable (fun x => Real.exp (-u n x)) (volume : Measure E) := by
      refine hBint.mono' (hu n).continuous.neg.rexp.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (neg_le_neg (hB n x))
    have h4 : MemLp (id : E → E) 4 (gibbs (u n)) :=
      gibbs_fourth_moment_of_quadratic_lower (by positivity : 0 < m/2) (hu n).continuous hI x₀ (hB n)
    exact gibbs_C11_lipschitzExponentialLSI (B := ⟨L n,hLn⟩) hm (hL n)
      ((hu n).differentiable (by norm_num)) ((checked_smooth_curvature% fderiv_lipschitz) (hu n) hm.le hLn (hH n))
      (strongConvex_of_hessian (hu n) (hH n)) hI h4
  intro f K hf
  have hfB (x : E) : f x ≤ ‖f‖ := (Real.le_norm_self _).trans (f.norm_coe_le_norm x)
  have hExpB (x : E) : ‖Real.exp (f x)‖ ≤ Real.exp ‖f‖ := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (hfB x)
  have hPotB (x : E) : ‖f x*Real.exp (f x)‖ ≤ ‖f‖*Real.exp ‖f‖ := by
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm x) (hExpB x) (norm_nonneg _) (norm_nonneg _)
  have hGrB (x : E) : ‖‖fderiv ℝ f x‖^2*Real.exp (f x)‖ ≤ (K:ℝ)^2*Real.exp ‖f‖ := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2)
      (hExpB x) (norm_nonneg _) (sq_nonneg _)
  have hE := gibbs_integral_bounded_measurable_limit f.continuous.measurable.exp
    (Real.exp_nonneg ‖f‖) hExpB hW (fun n => (hu n).continuous) hB ht hBint hWint
  have hP := gibbs_integral_bounded_measurable_limit
    (f.continuous.measurable.mul f.continuous.measurable.exp)
    (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hPotB hW
    (fun n => (hu n).continuous) hB ht hBint hWint
  have hF := gibbs_integral_bounded_measurable_limit
    (((measurable_fderiv ℝ f).norm.pow_const 2).mul f.continuous.measurable.exp)
    (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hGrB hW
    (fun n => (hu n).continuous) hB ht hBint hWint
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability hWint
  have hfI : Integrable (fun x => Real.exp (f x)) (gibbs W) := Integrable.of_bound
    f.continuous.measurable.exp.aestronglyMeasurable _ (Filter.Eventually.of_forall hExpB)
  exact le_of_tendsto_of_tendsto (hP.sub (hE.mul (hE.log (integral_exp_pos hfI).ne')))
    (hF.const_mul (1/(2*m))) (Filter.Eventually.of_forall fun n => hLSI n f K hf)

/-- Genuine T₂ with exactly the sharp strong convexity constant, requiring no
upper curvature, differentiability, or Hessian hypotheses on the reference. -/
theorem gibbs_lowerOnly_quadraticTransport (p : Measure E) [IsProbabilityMeasure p]
    {W : E → ℝ} {m : ℝ} (hm : 0 < m) (hW : Continuous W)
    (hconv : StrongConvexOn Set.univ m W)
    (x₀ : E) (hmode : ∀ x, W x₀ ≤ W x) (hp : MemLp (id : E → E) 2 p) :
    ENNReal.ofReal m * primalHalfW2Sq p (gibbs W) ≤ klDiv p (gibbs W) := by
  let : IsProbabilityMeasure (gibbs W) := gibbs_probability (gibbs_integrable_of_mode hm hconv hW x₀ hmode)
  have hq4 := gibbs_fourth_moment_of_mode hm hW hconv x₀ hmode
  exact quadraticTransport_of_lipschitzLSI p (gibbs W) volume (tilted_absolutelyContinuous _ _)
    hp (hq4.mono_exponent (by norm_num)) hm (gibbs_lowerOnly_lipschitzLSI hm hW hconv x₀ hmode)

end
end ColdStartV13.GibbsLowerCurvatureTransport
