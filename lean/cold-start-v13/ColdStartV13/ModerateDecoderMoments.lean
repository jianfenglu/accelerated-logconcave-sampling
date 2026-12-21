import ColdStartV13.ModerateDecoderGaussian
import ColdStartV13.ConvexGibbsSecondMoment
import ColdStartV13.GaussianGibbsIBP

/-!
# Exact decoder-equilibrium second moment in the source normalization
-/

namespace ColdStartV13.ModerateDecoderMoments

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.ModerateDecoderGaussian ColdStartV13.GibbsCurvature
open ColdStartV13.ConvexGibbsSecondMoment ColdStartV13.ProxEllipsoid ColdStartV13.ApproxLMCTransfer
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_stein {F : E → ℝ} (hF : Differentiable ℝ F)
    (hcv : ConvexOn ℝ univ F) (hmode : ∀ x, F 0 ≤ F x)
    {a : ℝ≥0} (ha : LipschitzWith a (gradient F))
    (hI : Integrable (fun x => Real.exp (-F x)) (volume : Measure E)) :
    Integrable (fun x => fderiv ℝ F x x) (gibbs F) ∧
      (∫ x, fderiv ℝ F x x ∂(gibbs F)) = Module.finrank ℝ E := by
  let p := gibbs F
  let : IsProbabilityMeasure p := gibbs_probability hI
  have hX : MemLp (id : E → E) 2 p := convex_gibbs_second_moment hF.continuous hcv hI
  have hD0 : gradient F 0 = 0 := gradient_at_mode_zero 0 hmode
  have hG : MemLp (gradient F) 2 p := ha.comp_memLp hD0 hX
  let b := stdOrthonormalBasis ℝ E
  let Z := fun i (x : E) => inner ℝ (b i) x
  have hZ (i : Fin (Module.finrank ℝ E)) : MemLp (Z i) 2 p := hX.const_inner (b i)
  have hS (i : Fin (Module.finrank ℝ E)) : MemLp (fun x => fderiv ℝ F x (b i)) 2 p := by
    simp_rw [← inner_gradient_left]
    exact hG.inner_const _
  have hI' (i : Fin (Module.finrank ℝ E)) :
      (∫ x, fderiv ℝ F x (b i)*Z i x ∂p) = 1 := by
    have hd (x : E) : HasFDerivAt (Z i) (innerSL ℝ (b i)) x := (innerSL ℝ (b i)).hasFDerivAt
    have h1 : (fun x => fderiv ℝ (Z i) x (b i)) = (fun _ => (1:ℝ)) := by
      funext x
      rw [(hd x).fderiv,innerSL_apply_apply,real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one,one_pow]
    have h := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul F (Z i) (b i)
      hF (fun x => (hd x).differentiableAt) hI (hS i) (hZ i) (by rw [h1]; change Integrable (fun _ => (1:ℝ)) p; exact integrable_const _)
    change (∫ x, fderiv ℝ (Z i) x (b i) ∂p) = _ at h
    rw [h1,integral_const,probReal_univ,one_smul] at h
    exact h.symm
  have hSZ (i : Fin (Module.finrank ℝ E)) : Integrable (fun x => fderiv ℝ F x (b i)*Z i x) p :=
    (hS i).integrable_mul (hZ i)
  have hpoint : (fun x => fderiv ℝ F x x) = fun x => ∑ i, fderiv ℝ F x (b i)*Z i x := by
    funext x
    conv_lhs => arg 2; rw [← b.sum_repr' x]
    simp only [map_sum,map_smul,smul_eq_mul,Z,mul_comm]
  rw [hpoint]
  exact ⟨integrable_finsetSum _ (fun i _ => hSZ i), by
    rw [integral_finsetSum _ (fun i _ => hSZ i)]
    simp only [hI',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]⟩

theorem gibbs_sharp_second {F : E → ℝ} (hF : Differentiable ℝ F)
    {α : ℝ} (hα : 0 < α) (hc : StrongConvexOn univ α F) (hmode : ∀ x, F 0 ≤ F x)
    {a : ℝ≥0} (hG : LipschitzWith a (gradient F)) :
    Integrable (fun x => ‖x‖^2) (gibbs F) ∧
      (∫ x, ‖x‖^2 ∂(gibbs F)) ≤ (Module.finrank ℝ E:ℝ)/α := by
  have hI := gibbs_integrable_of_mode hα hc hF.continuous 0 hmode
  have hcv := hc.convexOn (by intro r; dsimp only [Pi.zero_apply]; positivity)
  obtain ⟨hd,he⟩ := radial_stein hF hcv hmode hG hI
  have hx := convex_gibbs_second_moment hF.continuous hcv hI
  have hX := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  refine ⟨hX,(le_div_iff₀ hα).2 ?_⟩
  have hpoint (x : E) : α*‖x‖^2 ≤ fderiv ℝ F x x := by
    simpa only [gradient_at_mode_zero 0 hmode,sub_zero,inner_gradient_left] using strong_gradient_monotone hc hF 0 x
  have ht := integral_mono (hX.const_mul α) hd hpoint
  rw [integral_const_mul,he,mul_comm] at ht
  exact ht

/-- For prior curvature a/κ, observation variance one yields precisely
the source equilibrium second-moment bound d/m with m=a/(κ+a). -/
theorem observation_sharp_second {F : E → ℝ} (hF : Differentiable ℝ F)
    {a : ℝ≥0} (ha : 0 < a) {κ : ℝ} (hκ : 1 ≤ κ)
    (hc : StrongConvexOn univ ((a:ℝ)/κ) F)
    (hmode : ∀ x, F 0 ≤ F x) (hG : LipschitzWith a (gradient F)) :
    let m := (a:ℝ)/(κ+a)
    Integrable (fun x => ‖x‖^2) (observation (gibbs F)) ∧
      (∫ x, ‖x‖^2 ∂(observation (gibbs F))) ≤ (Module.finrank ℝ E:ℝ)/m := by
  intro m
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hk' : 0 < κ := by linarith
  have hI := gibbs_integrable_of_mode (div_pos ha' hk') hc hF.continuous 0 hmode
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hI
  obtain ⟨hi,hb⟩ := gibbs_sharp_second hF (div_pos ha' hk') hc hmode hG
  have h := gaussianStep_second_moment (gibbs F) (a:=id) measurable_id (τ:=1) zero_le_one hi
  have e : observation (gibbs F) = gaussianStep id 1 ∘ₘ gibbs F := by
    unfold observation
    simpa only [one_pow] using smooth_eq_comp (gibbs F) (s:=1) zero_le_one
  rw [e]
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp only [id_eq,one_mul]
  refine (add_le_add hb le_rfl).trans_eq ?_
  unfold m
  field_simp [ha'.ne',hk'.ne']

end
end ColdStartV13.ModerateDecoderMoments
