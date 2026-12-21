import ColdStartV13.ConditionalDensity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Smooth actual conditional CDFs under a Gaussian derivative envelope -/
namespace ColdStartV13.ConditionalCDFRegularity

open MeasureTheory Filter Set
open ColdStartV13.PositiveQuantile ColdStartV13.ParametricQuantile
open ColdStartV13.ConditionalDensity
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem contDiff_one_integral {A Z : Type*} [MeasurableSpace A]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {μ : Measure A}
    {F : Z → A → ℝ} {D : Z → A → Z →L[ℝ] ℝ}
    (hi : ∀ z, Integrable (F z) μ) (hmD : ∀ z, AEStronglyMeasurable (D z) μ)
    (hDer : ∀ z a, HasFDerivAt (fun z => F z a) (D z a) z)
    (hcD : ∀ a, Continuous (fun z => D z a))
    (hDom : ∀ z, ∃ s ∈ 𝓝 z, ∃ B : A → ℝ, Integrable B μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ s, ‖D x a‖ ≤ B a) :
    ContDiff ℝ 1 (fun z => ∫ a, F z a ∂μ) := by
  let T := fun z => ∫ a, D z a ∂μ
  have hT : Continuous T := continuous_iff_continuousAt.mpr fun z => by
    obtain ⟨s,hs,B,hB,hbound⟩ := hDom z
    apply continuousAt_of_dominated (Eventually.of_forall hmD) ?_ hB
      (Eventually.of_forall fun a => (hcD a).continuousAt)
    filter_upwards [hs] with x hx
    exact hbound.mono fun a ha => ha x hx
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨T,hT,?_⟩
  intro z
  obtain ⟨s,hs,B,hB,hbound⟩ := hDom z
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi z) (hmD z)
    hbound hB (Eventually.of_forall fun a x _ => hDer x a)

theorem cdf_shift_identity (f : ℝ → ℝ) (u : ℝ) :
    cumulative f u = ∫ y in Iic (0:ℝ), f (y+u) ∂volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) u).setIntegral_preimage_emb
    (MeasurableEquiv.addRight u).measurableEmbedding f (Iic u)
  have hs : (fun y : ℝ => y+u) ⁻¹' Iic u = Iic (0:ℝ) := by
    ext y
    change y+u ≤ u ↔ y ≤ 0
    constructor <;> intro h <;> linarith
  rw [hs] at h
  exact h.symm

/-- Real one-sided conditional CDF with no auxiliary density. Its
regularity follows from genuine raw Gaussian derivative domination in the
integrated coordinate. A positive marginal permits exact normalization. -/
theorem conditional_cdf_contDiff_of_gaussian_derivative
    {p : H × ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hi : ∀ x : H, Integrable (fun y => p (x,y)) volume)
    (hpos : ∀ xy, 0 < p xy)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hBound : ∀ x : H × ℝ, ‖fderiv ℝ p x‖ ≤ C*Real.exp (-c*x.2^2)) :
    ContDiff ℝ 1 (cum (conditionalDensity p)) := by
  let I : H →L[ℝ] H × ℝ := ContinuousLinearMap.inl ℝ H ℝ
  let σ := (volume : Measure ℝ).restrict (Iic 0)
  let M := fun x : H => ∫ y, p (x,y) ∂volume
  have h_cont : Continuous (fderiv ℝ p) := hp.continuous_fderiv (by norm_num)
  have hMD : ContDiff ℝ 1 M := by
    apply contDiff_one_integral (D:=fun x y => (fderiv ℝ p (x,y)).comp I) hi
    · intro z
      exact ((h_cont.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const).aestronglyMeasurable
    · intro z y
      have h : HasFDerivAt (fun x : H => (x,y)) I z := by
        simpa [I] using (I.hasFDerivAt (x:=z)).add_const ((0:H),y)
      exact (hp.differentiable_one (z,y)).hasFDerivAt.comp z h
    · intro y
      exact (h_cont.comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const
    · intro z
      refine ⟨univ,univ_mem,fun y => ‖I‖*(C*Real.exp (-c*y^2)),?_ ,?_⟩
      · exact ((integrable_exp_neg_mul_sq hc).const_mul C).const_mul ‖I‖
      · refine Eventually.of_forall fun y x _ => ?_
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        change ‖fderiv ℝ p (x,y)‖ * ‖I‖ ≤ ‖I‖ * (C*Real.exp (-c*y^2))
        rw [mul_comm ‖I‖]
        exact mul_le_mul_of_nonneg_right (hBound (x,y)) (norm_nonneg _)
  let R := fun x : H × ℝ => ∫ y, p (x.1,x.2+y) ∂σ
  have hRD : ContDiff ℝ 1 R := by
    apply contDiff_one_integral (D:=fun x y => fderiv ℝ p (x.1,x.2+y))
    · intro z
      have h := (hi z.1).comp_add_right z.2
      exact (h.congr (Eventually.of_forall fun y => by rw [add_comm])).integrableOn
    · intro z
      exact (h_cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))).aestronglyMeasurable
    · intro z y
      have h : HasFDerivAt (fun x : H × ℝ => (x.1,x.2+y))
          (ContinuousLinearMap.id ℝ (H × ℝ)) z := by
        have he : (fun x : H × ℝ => x+(0,y)) = fun x => (x.1,x.2+y) := by
          funext x
          rcases x with ⟨x,t⟩
          simp
        rw [← he]
        exact (hasFDerivAt_id (𝕜:=ℝ) z).add_const ((0:H),y)
      rw [← ContinuousLinearMap.comp_id (fderiv ℝ p (z.1,z.2+y))]
      exact (hp.differentiable_one (z.1,z.2+y)).hasFDerivAt.comp z h
    · intro y
      exact h_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    · intro z
      let s := Metric.ball z 1
      let B := fun y : ℝ => (C*Real.exp (c*(|z.2|+1)^2))*Real.exp (-(c/2)*y^2)
      refine ⟨s,Metric.ball_mem_nhds z (by norm_num),B,
        ((integrable_exp_neg_mul_sq (show 0<c/2 by positivity)).const_mul _).integrableOn,?_⟩
      refine Eventually.of_forall fun y x hx => ?_
      have hx₂ : |x.2-z.2| < 1 := by
        have hd : dist x.2 z.2 < 1 := (show dist x.2 z.2 ≤ dist x z from le_max_right _ _).trans_lt hx
        simpa only [Real.dist_eq] using hd
      have h₂ : |x.2| ≤ |z.2|+1 := by
        have hb := abs_add_le (x.2-z.2) z.2
        rw [sub_add_cancel] at hb
        linarith only [hb,hx₂]
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      rw [sq_abs] at hSq
      have hExpo : -c*(x.2+y)^2 ≤ c*(|z.2|+1)^2-(c/2)*y^2 := by
        have h1 := mul_le_mul_of_nonneg_left hSq hc.le
        have h2 := mul_nonneg (show 0 ≤ c/2 by positivity) (sq_nonneg (2*x.2+y))
        nlinarith only [h1,h2]
      refine (hBound (x.1,x.2+y)).trans ?_
      unfold B
      rw [mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hExpo])) hC
  have hEq : cum (conditionalDensity p) = fun x => R x / M x.1 := by
    funext x
    unfold cum cumulative conditionalDensity
    rw [integral_div]
    change cumulative (fun y => p (x.1,y)) x.2 / prefixMass p x.1 = _
    rw [cdf_shift_identity]
    have hAdd : (fun y => p (x.1,y+x.2)) = fun y => p (x.1,x.2+y) := by
      funext y
      rw [add_comm]
    rw [hAdd]
    rfl
  rw [hEq]
  exact hRD.div (hMD.comp contDiff_fst)
    (fun x => (prefixMass_pos (fun z => hp.continuous.comp (continuous_const.prodMk continuous_id))
      hi hpos x.1).ne')

end
end ColdStartV13.ConditionalCDFRegularity
