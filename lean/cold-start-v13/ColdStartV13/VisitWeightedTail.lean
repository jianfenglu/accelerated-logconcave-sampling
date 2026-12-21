import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Weighted operator tail in Appendix B
A conditional fourth moment is paired directly with the retained score
mean; only the residual score requires an unconditional fourth moment.
-/

namespace ColdStartV13.VisitWeightedTail

open MeasureTheory
noncomputable section
variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
variable [NormedAddCommGroup E]

theorem norm_sq_add_le (x y : E) :
    ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
  exact h.trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

theorem norm_four_add_le (x y : E) :
    ‖x+y‖^4 ≤ 8*(‖x‖^4+‖y‖^4) := by
  have h := pow_le_pow_left₀ (sq_nonneg ‖x+y‖) (norm_sq_add_le x y) 2
  have hc : (2*(‖x‖^2+‖y‖^2))^2 ≤ 8*(‖x‖^4+‖y‖^4) := by
    nlinarith [sq_nonneg (‖x‖^2-‖y‖^2)]
  exact (show ‖x+y‖^4 = (‖x+y‖^2)^2 by ring).le.trans (h.trans hc)

variable [NormedSpace ℝ E] [CompleteSpace E]

theorem centered_fourth (μ : @Measure Ω m₀) {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (u g : Ω → E) (hu : Integrable u μ) (hg : Integrable g μ)
    (hgMeas : StronglyMeasurable[m] g)
    (hfour : Integrable (fun x => ‖u x-g x‖^4) μ) :
    Integrable (fun x => ‖u x-(μ[u | m]) x‖^4) μ ∧
    (∫ x, ‖u x-(μ[u | m]) x‖^4 ∂μ) ≤ 16 * ∫ x, ‖u x-g x‖^4 ∂μ := by
  let V := u-g
  let K := μ[V | m]
  have hf : Integrable (fun x => ‖V x‖^4) μ := hfour
  have hfr : Integrable (fun x => ‖V x‖^(4:ℝ)) μ := by
    simpa [Real.rpow_natCast] using hf
  have hcost := integral_norm_condExp_rpow_le (m := m) (p := (4:ℝ)) (by norm_num) hfr
  have hik := Integrable.norm_condExp_rpow_le (m := m) (p := (4:ℝ)) (by norm_num) hfr
  have hik' : Integrable (fun x => ‖K x‖^4) μ := by
    refine (integrable_condExp (μ := μ) (m := m) (f := fun x => ‖V x‖^(4:ℝ))).mono'
      (show AEStronglyMeasurable[m₀] (fun x => ‖K x‖^4) μ from
      (integrable_condExp (μ := μ) (m := m) (f := V)).aestronglyMeasurable.norm.pow 4) ?_
    filter_upwards [hik] with x hx
    simpa [K,Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using hx
  have hcost' : (∫ x, ‖K x‖^4 ∂μ) ≤ ∫ x, ‖V x‖^4 ∂μ := by
    simpa [K,Real.rpow_natCast] using hcost
  have hK := condExp_sub hu hg m
  rw [condExp_of_stronglyMeasurable hm hgMeas hg] at hK
  have heq : (fun x => u x-(μ[u | m]) x) =ᵐ[μ] fun x => V x-K x := by
    filter_upwards [hK] with x hx
    rw [show K x = (μ[u | m]) x-g x from hx]
    change u x-(μ[u | m]) x = u x-g x-((μ[u | m]) x-g x)
    abel
  let G := fun x => ‖u x-(μ[u | m]) x‖^4
  let bound := fun x => 8*(‖V x‖^4+‖K x‖^4)
  have hb : ∀ᵐ x ∂μ, G x ≤ bound x := by
    filter_upwards [heq] with x hx
    dsimp only [G,bound]
    rw [hx]
    simpa [sub_eq_add_neg] using norm_four_add_le (V x) (-K x)
  have hbi : Integrable bound μ := (hf.add hik').const_mul 8
  have hmeas : AEStronglyMeasurable[m₀] G μ :=
    (hu.aestronglyMeasurable.sub (integrable_condExp (μ := μ) (m := m) (f := u)).aestronglyMeasurable).norm.pow _
  have hi : Integrable G μ := hbi.mono' hmeas (by
    filter_upwards [hb] with x hx
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)])
  refine ⟨hi,(integral_mono_ae hi hbi hb).trans ?_⟩
  change (∫ x, 8*(‖V x‖^4+‖K x‖^4) ∂μ) ≤ _
  rw [integral_const_mul,integral_add hf hik']

  change 8*((∫ x, ‖V x‖^4 ∂μ)+(∫ x, ‖K x‖^4 ∂μ)) ≤ 16*∫ x, ‖V x‖^4 ∂μ
  linarith [hcost']

/-- The tested scalar W is the squared operator norm above the cutoff,
not the operator norm itself. This preserves the manuscript's fourth moment. -/
theorem weighted_tail (μ : @Measure Ω m₀) {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] [IsProbabilityMeasure μ]
    (u : Ω → E) (U W : Ω → ℝ) (η a : ℝ) (hη : 0 < η)
    (hu₂ : Integrable (fun x => ‖u x‖^2) μ)
    (hW : Integrable W μ) (hW₂ : Integrable (fun x => (W x)^2) μ)
    (hWnn : 0 ≤ᵐ[μ] W) (hWce₂ : μ[(fun x => (W x)^2) | m] ≤ᵐ[μ] fun _ => η^2)
    (hU : AEStronglyMeasurable[m₀] U μ) (hUnn : 0 ≤ᵐ[μ] U)
    (hCut : U ≤ᵐ[μ] fun x => a+W x)
    (hF₄ : Integrable (fun x => ‖u x-(μ[u | m]) x‖^4) μ)
    (hMixed : Integrable (fun x => W x * ‖(μ[u | m]) x‖^2) μ) :
    Integrable (fun x => U x*‖u x‖^2) μ ∧
      (∫ x, U x*‖u x‖^2 ∂μ) ≤
        (a+2*η)*(∫ x, ‖u x‖^2 ∂μ) +
          η*(1+∫ x, ‖u x-(μ[u | m]) x‖^4 ∂μ) := by
  let V := μ[u | m]
  let M := fun x => ‖V x‖^2
  let F := fun x => ‖u x-V x‖^2
  have hm' : Integrable M μ := by
    have hi : Integrable (fun x => ‖u x‖^(2:ℝ)) μ := by simpa [Real.rpow_natCast] using hu₂
    have hh := Integrable.norm_condExp_rpow_le (m := m) (p := (2:ℝ)) (by norm_num) hi
    refine (integrable_condExp (μ := μ) (m := m) (f := fun x => ‖u x‖^(2:ℝ))).mono'
      (show AEStronglyMeasurable[m₀] M μ from
      (integrable_condExp (μ := μ) (m := m) (f := u)).aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hh] with x hx
    simpa [M,V,Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg _)] using hx
  have hm₂ : (∫ x, M x ∂μ) ≤ ∫ x, ‖u x‖^2 ∂μ := by
    have hi : Integrable (fun x => ‖u x‖^(2:ℝ)) μ := by simpa [Real.rpow_natCast] using hu₂
    simpa [M,V,Real.rpow_natCast] using
      integral_norm_condExp_rpow_le (m := m) (p := (2:ℝ)) (by norm_num) hi
  have hWce : μ[W | m] ≤ᵐ[μ] fun _ => η := by
    have hi : Integrable (fun x => ‖W x‖^(2:ℝ)) μ := by
      simpa [Real.rpow_natCast,sq_abs] using hW₂
    have h1 := Integrable.norm_condExp_rpow_le (m := m) (p := (2:ℝ)) (by norm_num) hi
    have h2 : (fun x => ((μ[W | m]) x)^2) ≤ᵐ[μ] μ[(fun x => (W x)^2) | m] := by
      simpa [Real.rpow_natCast,sq_abs] using h1
    filter_upwards [h2,hWce₂] with x hx hx'
    exact (sq_le_sq₀ (abs_nonneg _) hη.le).mp
      (by simpa only [sq_abs] using hx.trans hx') |>.trans' (le_abs_self _)
  have ho : (∫ x, (W x)^2 ∂μ) ≤ η^2 := by
    rw [←integral_condExp (μ := μ) (f := fun x => (W x)^2) hm]
    exact (integral_mono_ae integrable_condExp (integrable_const _) hWce₂).trans_eq (by simp)
  have hmMeas : AEStronglyMeasurable[m] M μ :=
    ((stronglyMeasurable_condExp (f := u) (μ := μ) (m := m)).norm.pow _).aestronglyMeasurable
  have hWr : (∫ x, W x*M x ∂μ) ≤ η*∫ x, M x ∂μ := by
    have hMix : Integrable (M*W) μ := by
      change Integrable (fun x => M x*W x) μ
      simpa only [mul_comm (M _) (W _)] using hMixed
    have hh := condExp_mul_of_aestronglyMeasurable_left hmMeas hMix hW
    have hi : Integrable (M*μ[W | m]) μ := integrable_condExp.congr hh
    have he : (∫ x, W x*M x ∂μ) = ∫ x, (M*μ[W | m]) x ∂μ := by
      simp_rw [mul_comm (W _) (M _)]
      exact (integral_condExp hm).symm.trans (integral_congr_ae hh)
    rw [he,←integral_const_mul]
    apply integral_mono_ae hi (hm'.const_mul η)
    filter_upwards [hWce] with x hx
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hNorm (x : Ω) : ‖u x‖^2 ≤ 2*(M x+F x) := by
    have hh := norm_sq_add_le (V x) (u x-V x)
    simpa [M,F,show V x+(u x-V x) = u x by abel] using hh
  have hYoung (x : Ω) :
      2*W x*F x ≤ η⁻¹ * (W x)^2 + η * ‖u x-V x‖^4 := by
    have he : (F x)^2 = ‖u x-V x‖^4 := by dsimp [F]; ring
    have h := sq_nonneg (W x-η*F x)
    have hY : η*(2*W x*F x) ≤ η*(η⁻¹ * (W x)^2 + η * ‖u x-V x‖^4) := by
      rw [mul_add, ←mul_assoc η η⁻¹, mul_inv_cancel₀ hη.ne',one_mul,←he]
      nlinarith
    exact le_of_mul_le_mul_left hY hη
  let G := fun x => U x*‖u x‖^2
  let H := fun x => a*‖u x‖^2 + 2*(W x*M x)+(η⁻¹ * (W x)^2 + η*‖u x-V x‖^4)
  have hHi : Integrable H μ :=
    ((hu₂.const_mul a).add (hMixed.const_mul 2)).add ((hW₂.const_mul _).add (hF₄.const_mul η))
  have hGH : G ≤ᵐ[μ] H := by
    filter_upwards [hCut,hWnn] with x hxC hxW
    dsimp only [G,H]
    have hs := mul_le_mul_of_nonneg_right hxC (sq_nonneg ‖u x‖)
    have ht := mul_le_mul_of_nonneg_left (hNorm x) hxW
    have hy := hYoung x
    nlinarith
  have hGi : Integrable G μ := hHi.mono' (hU.mul (by
    exact hu₂.aestronglyMeasurable)) (by
    filter_upwards [hGH,hUnn] with x hx hnn
    rwa [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg ‖u x‖))])
  refine ⟨hGi,(integral_mono_ae hGi hHi hGH).trans ?_⟩
  change (∫ x, a*‖u x‖^2 + 2*(W x*M x)+(η⁻¹*(W x)^2+η*‖u x-V x‖^4) ∂μ) ≤ _
  have hi₁ : Integrable (fun x => a*‖u x‖^2+2*(W x*M x)) μ :=
    (hu₂.const_mul a).add (hMixed.const_mul 2)
  have hi₂ : Integrable (fun x => η⁻¹*(W x)^2+η*‖u x-V x‖^4) μ :=
    (hW₂.const_mul η⁻¹).add (hF₄.const_mul η)
  have he₀ := integral_add hi₁ hi₂
  have he₁ := integral_add (hu₂.const_mul a) (hMixed.const_mul (2:ℝ))
  have he₂ := integral_add (hW₂.const_mul η⁻¹) (hF₄.const_mul η)
  change (∫ x, a*‖u x‖^2+2*(W x*M x)+(η⁻¹*(W x)^2+η*‖u x-V x‖^4) ∂μ) =
    (∫ x, a*‖u x‖^2+2*(W x*M x) ∂μ)+(∫ x, η⁻¹*(W x)^2+η*‖u x-V x‖^4 ∂μ) at he₀
  change (∫ x, a*‖u x‖^2+2*(W x*M x) ∂μ) =
    (∫ x, a*‖u x‖^2 ∂μ)+(∫ x, 2*(W x*M x) ∂μ) at he₁
  change (∫ x, η⁻¹*(W x)^2+η*‖u x-V x‖^4 ∂μ) =
    (∫ x, η⁻¹*(W x)^2 ∂μ)+(∫ x, η*‖u x-V x‖^4 ∂μ) at he₂
  rw [he₀,he₁,he₂]
  simp_rw [integral_const_mul]
  have hWR := hWr.trans (mul_le_mul_of_nonneg_left hm₂ hη.le)
  have hO : η⁻¹ * (∫ x,(W x)^2 ∂μ) ≤ η := by
    apply (mul_le_mul_of_nonneg_left ho (inv_nonneg.mpr hη.le)).trans_eq
    rw [pow_two,←mul_assoc,mul_comm η⁻¹ η,mul_inv_cancel₀ hη.ne',one_mul]
  dsimp only [V] at hWR hO ⊢
  nlinarith

/-- The auxiliary mixed product is automatically integrable for an
    L⁴ score. Its magnitude is not used in the tail bound. -/
theorem mixed_integrable (μ : @Measure Ω m₀) (m : MeasurableSpace Ω)
    (u : Ω → E) (W : Ω → ℝ)
    (hW : Integrable W μ) (hW₂ : Integrable (fun x => (W x)^2) μ)
    (hu₄ : Integrable (fun x => ‖u x‖^4) μ) :
    Integrable (fun x => W x*‖(μ[u | m]) x‖^2) μ := by
  have hu₄' : Integrable (fun x => ‖u x‖^(4:ℝ)) μ := by simpa [Real.rpow_natCast] using hu₄
  have hh := Integrable.norm_condExp_rpow_le (m := m) (p := (4:ℝ)) (by norm_num) hu₄'
  have hm := (integrable_condExp (μ := μ) (m := m) (f := u)).aestronglyMeasurable.norm
  have h₁ : Integrable (fun x => ‖(μ[u | m]) x‖^4) μ := by
    refine (integrable_condExp (μ := μ) (m := m) (f := fun x => ‖u x‖^(4:ℝ))).mono'
      (hm.pow 4) ?_
    filter_upwards [hh] with x hx
    simpa [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using hx
  have h₂ : Integrable (fun x => (W x)^2+‖(μ[u | m]) x‖^4) μ := hW₂.add h₁
  refine h₂.mono' (hW.aestronglyMeasurable.mul (hm.pow 2)) ?_
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_mul,Real.norm_eq_abs (W x),Real.norm_of_nonneg (sq_nonneg ‖(μ[u | m]) x‖)]
    nlinarith [sq_nonneg (|W x|-‖(μ[u | m]) x‖^2),sq_abs (W x),
      mul_nonneg (abs_nonneg (W x)) (sq_nonneg ‖(μ[u | m]) x‖)])

theorem weighted_tail_score (μ : @Measure Ω m₀) {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] [IsProbabilityMeasure μ]
    (u g : Ω → E) (U W : Ω → ℝ) (η a : ℝ) (hη : 0 < η)
    (hu : Integrable u μ) (hg : Integrable g μ) (hgMeas : StronglyMeasurable[m] g)
    (hu₂ : Integrable (fun x => ‖u x‖^2) μ)
    (hu₄ : Integrable (fun x => ‖u x‖^4) μ)
    (hfour : Integrable (fun x => ‖u x-g x‖^4) μ)
    (hW : Integrable W μ) (hW₂ : Integrable (fun x => (W x)^2) μ)
    (hWnn : 0 ≤ᵐ[μ] W) (hWce₂ : μ[(fun x => (W x)^2) | m] ≤ᵐ[μ] fun _ => η^2)
    (hU : AEStronglyMeasurable[m₀] U μ) (hUnn : 0 ≤ᵐ[μ] U)
    (hCut : U ≤ᵐ[μ] fun x => a+W x) :
    Integrable (fun x => U x*‖u x‖^2) μ ∧
      (∫ x, U x*‖u x‖^2 ∂μ) ≤
        (a+2*η)*(∫ x, ‖u x‖^2 ∂μ) + η*(1+16*∫ x, ‖u x-g x‖^4 ∂μ) := by
  obtain ⟨hF₄,hres⟩ := centered_fourth μ hm u g hu hg hgMeas hfour
  obtain ⟨hi,he⟩ := weighted_tail μ hm u U W η a hη hu₂ hW hW₂ hWnn hWce₂ hU hUnn hCut
    hF₄ (mixed_integrable μ m u W hW hW₂ hu₄)
  refine ⟨hi,he.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hη.le) _)⟩
  linarith [hres]

end
end ColdStartV13.VisitWeightedTail
