import ColdStartV13.VisitEasyMixedTerm
import ColdStartV13.VisitDimensionAdjoint

/-!
# Pairing the relative score with the rescaled Gram adjoint
The auxiliary score is allowed to be restricted to the support of the
Gram adjoint. Thus the unweighted score need only have a local second
moment for the smooth norm approximation error.
-/

namespace ColdStartV13.VisitGramPair

open MeasureTheory Finset Real
open ColdStartV13.VisitEasyMixedTerm
open ColdStartV13.VisitAdjointAlgebra
open ColdStartV13.VisitDimensionAdjoint

noncomputable section
variable {I A X : Type*} [Fintype I] [Fintype A] [MeasurableSpace X]

theorem energy_scale (r : ℝ) (v : I → ℝ) :
    sqEnergy (fun i => r*v i) = r^2*sqEnergy v := by
  unfold sqEnergy
  simp_rw [mul_pow,←mul_sum]

theorem pair_scale (r s : ℝ) (v w : I → ℝ) :
    pair (fun i => r*v i) (fun i => s*w i) = (r*s)*pair v w := by
  unfold pair
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem pair_self (v : I → ℝ) : pair v v = sqEnergy v := by
  simp [pair,sqEnergy,pow_two]

theorem energy_nonneg (v : I → ℝ) : 0 ≤ sqEnergy v := sum_nonneg fun _ _ => sq_nonneg _

theorem smooth_gram_score_bound (μ : Measure X) (r ρ : X → ℝ) (c : X → I → ℝ)
    (e : ℝ) (he : 0 ≤ e)
    (hc : ∀ i, Measurable (fun x => c x i))
    (hr : Measurable r) (hρ : Measurable ρ)
    (hR : ∀ᵐ x ∂μ, 0 ≤ r x ∧ 0 ≤ ρ x ∧ r x ≤ ρ x+e)
    (hC : Integrable (fun x => sqEnergy (c x)) μ)
    (hρC : Integrable (fun x => ρ x^2*sqEnergy (c x)) μ) :
    Integrable (fun x => r x^2*sqEnergy (c x)) μ ∧
      √(∫ x, r x^2*sqEnergy (c x) ∂μ) ≤
        √(∫ x, ρ x^2*sqEnergy (c x) ∂μ)+e*√(∫ x, sqEnergy (c x) ∂μ) := by
  obtain ⟨hP,hPbd⟩ := integrated_abs_pair_bound μ (fun x i => ρ x*c x i) c
    (fun i => hρ.mul (hc i)) hc (by simpa only [energy_scale] using hρC) hC
  have hP' : ∀ x, pair (fun i => ρ x*c x i) (c x) = ρ x*sqEnergy (c x) := by
    intro x
    have h := pair_scale (ρ x) 1 (c x) (c x)
    simpa only [one_mul,mul_one,pair_self] using h
  simp_rw [hP',energy_scale] at hP hPbd
  let D := fun x => ρ x^2*sqEnergy (c x)
  let C := fun x => sqEnergy (c x)
  let M := fun x => ρ x*sqEnergy (c x)
  have hiB : Integrable (fun x => D x+2*e*M x+e^2*C x) μ :=
    ((hρC.add (hP.const_mul (2*e))).add (hC.const_mul (e^2)))
  have hEn : Measurable C :=
    Finset.measurable_sum _ fun i _ => (hc i).pow_const 2
  have hB : ∀ᵐ x ∂μ, r x^2*C x ≤ D x+2*e*M x+e^2*C x := by
    filter_upwards [hR] with x hx
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2.2 2) (energy_nonneg (c x))
    exact hh.trans_eq (by dsimp [C,D,M]; ring)
  have hi : Integrable (fun x => r x^2*C x) μ :=
    hiB.mono' ((hr.pow_const 2).mul hEn).aestronglyMeasurable (by
      filter_upwards [hB] with x hx
      rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg _))])
  refine ⟨hi,?_⟩
  have h1 := integral_mono_ae hi hiB hB
  have hE : (∫ x, D x+2*e*M x+e^2*C x ∂μ) =
      (∫ x, D x ∂μ)+2*e*(∫ x, M x ∂μ)+e^2*(∫ x, C x ∂μ) := by
    have h₀ := integral_add ((hρC.add (hP.const_mul (2*e)))) (hC.const_mul (e^2))
    have h₁ := integral_add hρC (hP.const_mul (2*e))
    change (∫ x, D x+2*e*M x+e^2*C x ∂μ) =
      (∫ x, D x+2*e*M x ∂μ)+(∫ x, e^2*C x ∂μ) at h₀
    change (∫ x, D x+2*e*M x ∂μ) =
      (∫ x, D x ∂μ)+(∫ x, 2*e*M x ∂μ) at h₁
    rw [h₀,h₁,integral_const_mul,integral_const_mul]
  have hD₀ : 0 ≤ ∫ x, D x ∂μ := integral_nonneg (fun x =>
    mul_nonneg (sq_nonneg _) (energy_nonneg _))
  have hC₀ : 0 ≤ ∫ x, C x ∂μ := integral_nonneg (fun x => energy_nonneg _)
  have hM : (∫ x, M x ∂μ) ≤ √(∫ x, D x ∂μ)*√(∫ x, C x ∂μ) := by
    exact (integral_mono hP hP.abs (fun _ => le_abs_self _)).trans hPbd
  have hLast : (∫ x, r x^2*C x ∂μ) ≤ (√(∫ x, D x ∂μ)+e*√(∫ x, C x ∂μ))^2 := by
    rw [hE] at h1
    have hM' := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*e by positivity)
    refine h1.trans ?_
    rw [add_pow_two, mul_pow,Real.sq_sqrt hD₀,Real.sq_sqrt hC₀]
    nlinarith only [hM']
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity,hLast⟩

theorem scaled_adjoint_pairing (μ : Measure X) (r ρ : X → ℝ) (u c q : X → I → ℝ)
    (e : ℝ) (he : 0 ≤ e)
    (hc : ∀ i, Measurable (fun x => c x i))
    (hq : ∀ i, Measurable (fun x => q x i))
    (hr : Measurable r) (hρ : Measurable ρ)
    (hR : ∀ᵐ x ∂μ, 0 < r x ∧ 0 ≤ ρ x ∧ r x ≤ ρ x+e)
    (hSupport : ∀ᵐ x ∂μ, ∀ i, u x i*q x i = c x i*q x i)
    (hC : Integrable (fun x => sqEnergy (c x)) μ)
    (hρC : Integrable (fun x => ρ x^2*sqEnergy (c x)) μ)
    (hQ : Integrable (fun x => (r x)⁻¹^2*sqEnergy (q x)) μ) :
    Integrable (fun x => pair (u x) (q x)) μ ∧
      |∫ x, pair (u x) (q x) ∂μ| ≤
        (√(∫ x, ρ x^2*sqEnergy (c x) ∂μ)+e*√(∫ x, sqEnergy (c x) ∂μ))*
          √(∫ x, (r x)⁻¹^2*sqEnergy (q x) ∂μ) := by
  obtain ⟨hC',hb⟩ := smooth_gram_score_bound μ r ρ c e he hc hr hρ
    (hR.mono (fun _ h => ⟨h.1.le,h.2⟩)) hC hρC
  let C := fun x i => r x*c x i
  let Q := fun x i => (r x)⁻¹*q x i
  obtain ⟨hi,hI⟩ := integrated_abs_pair_bound μ C Q
    (fun i => hr.mul (hc i)) (fun i => hr.inv.mul (hq i))
    (by simpa only [C,energy_scale] using hC') (by simpa only [Q,energy_scale] using hQ)
  have hEq : (fun x => pair (u x) (q x)) =ᵐ[μ] fun x => pair (C x) (Q x) := by
    filter_upwards [hR,hSupport] with x hx hs
    dsimp only [C,Q]
    rw [pair_scale,mul_inv_cancel₀ hx.1.ne',one_mul]
    exact sum_congr rfl (fun i _ => hs i)
  refine ⟨hi.congr hEq.symm,?_⟩
  rw [integral_congr_ae hEq]
  simp_rw [C,Q,energy_scale] at hI
  exact abs_integral_le_integral_abs.trans (hI.trans
    (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)))

theorem exact_error_pair (J u : I → ℝ) (R : Rows I A) (D : Jet I A) :
    error J u R D = 2*pair (divergence J R D) (rawScore R u) -
      pair u (divergence J (gram R) (gramJet R D)) := by
  unfold error pair
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  congr 1
  unfold transposeDivergence rawScore
  simp_rw [mul_sum]
  rw [sum_comm (f := fun i a => u i*(2*(R a i*divergence J R D a)))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

theorem position_gram_test (μ : Measure X) (J u : X → I → ℝ)
    (R : X → Rows I A) (D : X → Jet I A) (r ρ : X → ℝ) (c q : X → I → ℝ)
    (Ad Ry : X → A → ℝ) (C : X → ℝ) (e E : ℝ) (he : 0 ≤ e)
    (hAd : ∀ x, Ad x = divergence (J x) (R x) (D x))
    (hRy : ∀ x, Ry x = rawScore (R x) (u x))
    (hq' : ∀ x, q x = divergence (J x) (gram (R x)) (gramJet (R x) (D x)))
    (hR : ∀ᵐ x ∂μ, 0 < r x ∧ 0 ≤ ρ x ∧ r x ≤ ρ x+e)
    (hOp : ∀ᵐ x ∂μ, RawOpBound (R x) (ρ x))
    (hSupport : ∀ᵐ x ∂μ, ∀ i, u x i*q x i = c x i*q x i)
    (hCut : ∀ᵐ x ∂μ, sqEnergy (c x) ≤ sqEnergy (u x))
    (hAm : ∀ i, Measurable (fun x => Ad x i)) (hRm : ∀ i, Measurable (fun x => Ry x i))
    (hcm : ∀ i, Measurable (fun x => c x i)) (hqm : ∀ i, Measurable (fun x => q x i))
    (hr : Measurable r) (hρ : Measurable ρ)
    (hA : Integrable (fun x => sqEnergy (Ad x)) μ)
    (hC : Integrable (fun x => sqEnergy (c x)) μ)
    (hU : Integrable (fun x => ρ x^2*sqEnergy (u x)) μ)
    (hQ : Integrable (fun x => (r x)⁻¹^2*sqEnergy (q x)) μ)
    (hE : (∫ x, C x ∂μ)+(∫ x, ρ x^2*sqEnergy (u x) ∂μ) ≤ E)
    (hC₀ : 0 ≤ ∫ x, C x ∂μ)
    (hB : (∫ x, sqEnergy (Ad x) ∂μ) ≤
      (∫ x, C x ∂μ)+(∫ x, error (J x) (u x) (R x) (D x) ∂μ)) :
      (∫ x, sqEnergy (Ad x) ∂μ) ≤ E+2*√E*√(∫ x, sqEnergy (Ad x) ∂μ)+
        (√E+e*√(∫ x, sqEnergy (c x) ∂μ))*√(∫ x, (r x)⁻¹^2*sqEnergy (q x) ∂μ) := by
  have hRF : (fun x => sqEnergy (Ry x)) ≤ᵐ[μ] fun x => ρ x^2*sqEnergy (u x) := by
    filter_upwards [hOp] with x hx
    simpa only [hRy,sqEnergy,scoreCost,sqNorm] using hx (u x)
  have hRFm : Measurable (fun x => sqEnergy (Ry x)) :=
    Finset.measurable_sum _ fun i _ => (hRm i).pow_const 2
  have hRi := hU.mono' hRFm.aestronglyMeasurable
    (hRF.mono (fun x h => by rwa [Real.norm_of_nonneg (energy_nonneg _)]))
  have hSm : Measurable (fun x => ρ x^2*sqEnergy (c x)) :=
    (hρ.pow_const 2).mul (Finset.measurable_sum _ fun i _ => (hcm i).pow_const 2)
  have hSF : (fun x => ρ x^2*sqEnergy (c x)) ≤ᵐ[μ] fun x => ρ x^2*sqEnergy (u x) :=
    hCut.mono (fun x hx => mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  have hSi := hU.mono' hSm.aestronglyMeasurable
    (hSF.mono (fun x h => by
      rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (energy_nonneg _))]))
  obtain ⟨hPi,hP⟩ := integrated_abs_pair_bound μ Ad Ry hAm hRm hA hRi
  obtain ⟨hQi,hG⟩ := scaled_adjoint_pairing μ r ρ u c q e he hcm hqm hr hρ hR hSupport hC hSi hQ
  have h₂ : (∫ x, ρ x^2*sqEnergy (u x) ∂μ) ≤ E := by linarith
  have hC_E : (∫ x, C x ∂μ) ≤ E := by
    have haux := integral_nonneg (μ := μ) (f := fun x => ρ x^2*sqEnergy (u x))
      (fun _ => mul_nonneg (sq_nonneg _) (energy_nonneg _))
    linarith
  have hPe : (∫ x, pair (Ad x) (Ry x) ∂μ) ≤ √(∫ x, sqEnergy (Ad x) ∂μ)*√E :=
      ((integral_mono hPi hPi.abs (fun _ => le_abs_self _)).trans hP).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((integral_mono_ae hRi hU hRF).trans h₂))
          (sqrt_nonneg _))
  have hGe : -(∫ x, pair (u x) (q x) ∂μ) ≤
      (√E+e*√(∫ x, sqEnergy (c x) ∂μ))*√(∫ x, (r x)⁻¹^2*sqEnergy (q x) ∂μ) := by
    refine (neg_le_abs _).trans (hG.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)))
    exact add_le_add_left (sqrt_le_sqrt ((integral_mono_ae hSi hU hSF).trans h₂)) _
  have hp2 := hPi.const_mul (2:ℝ)
  have hErr : (∫ x, error (J x) (u x) (R x) (D x) ∂μ) =
      2*(∫ x, pair (Ad x) (Ry x) ∂μ) - ∫ x, pair (u x) (q x) ∂μ := by
    simp_rw [exact_error_pair,←hAd,←hRy,←hq']
    rw [integral_sub hp2 hQi,integral_const_mul]
  rw [hErr] at hB
  linarith [show √(∫ x, sqEnergy (Ad x) ∂μ)*√E = √E*√(∫ x, sqEnergy (Ad x) ∂μ) by ring]

end
end ColdStartV13.VisitGramPair
