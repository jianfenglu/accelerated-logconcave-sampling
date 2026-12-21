import ColdStartV13.VisitImpulseNativePhaseDraw

namespace ColdStartV13.VisitImpulseNativePhaseDrawBound
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.VisitImpulseNativePhaseDraw
open scoped ENNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "G" => (((X × X) × X) × A)

/-- Uniform in the original finite-p observation and all admissible
length coefficients. Neither position nor either true Gaussian input
is discarded in this qualitative size bound. -/
theorem draw_bound {β : ℝ} (hb : 0 < β) (hβ : β^2 < 1)
    (e : Fin m → ℝ) (he : (∑ j,e j^2) = β^2) (z : G) :
    ‖draw β e z‖ ≤ 4*‖z‖ := by
  let J : X →L[ℝ] A := axis β e
  have hJ : ∀ v : X, ‖J v‖ = ‖v‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self J).mpr (axis_unit hb e he)
  have hJN : ‖J‖ ≤ 1 := J.opNorm_le_bound (by norm_num) (fun v => by rw [hJ,one_mul])
  have hJA : ‖J.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map J).trans_le hJN
  have hx : ‖z.1.1.1‖ ≤ ‖z‖ :=
    (norm_fst_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
  have hv : ‖z.1.1.2‖ ≤ ‖z‖ :=
    (norm_snd_le z.1.1).trans ((norm_fst_le z.1).trans (norm_fst_le z))
  have hg : ‖z.1.2‖ ≤ ‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have ha : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hb' : β ≤ 1 := (sq_le_sq₀ hb.le (by norm_num : (0 : ℝ) ≤ 1)).1 (by simpa using hβ.le)
  have hσ : Real.sqrt (1-β^2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1-β^2 ≤ (1 : ℝ) from sub_le_self _ (sq_nonneg _))
  let u := observe β (z.1.1.2,z.1.2)
  have hu : ‖u‖ ≤ 2*‖z‖ := by
    change ‖β • z.1.1.2 + Real.sqrt (1-β^2) • z.1.2‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h₁ := (mul_le_mul_of_nonneg_right hb' (norm_nonneg z.1.1.2)).trans (by simpa using hv)
    have h₂ := (mul_le_mul_of_nonneg_right hσ (norm_nonneg z.1.2)).trans (by simpa using hg)
    linarith only [h₁,h₂]
  have hProj : ‖J.adjoint z.2‖ ≤ ‖z‖ :=
    (J.adjoint.le_opNorm z.2).trans
      ((mul_le_mul_of_nonneg_right hJA (norm_nonneg z.2)).trans (by simpa using ha))
  have hRep : ‖replaceProjection J u z.2‖ ≤ 4*‖z‖ := by
    unfold replaceProjection
    refine (norm_add_le _ _).trans ?_
    rw [hJ]
    have hSub := (norm_sub_le u (J.adjoint z.2)).trans (add_le_add hu hProj)
    linarith only [ha,hSub]
  change ‖(z.1.1.1,replaceProjection J u z.2)‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (hx.trans (by nlinarith only [norm_nonneg z])) hRep

/-- The uniform squared-moment price on the exact same joint phase,
before averaging the sampled length and analysis precision. -/
theorem phase_square (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] {β : ℝ}
    (hb : 0 < β) (hβ : β^2 < 1) (e : Fin m → ℝ) (he : (∑ j,e j^2) = β^2) :
    (∫⁻ y : X × A, ENNReal.ofReal (‖y‖^2) ∂phase Λ β e) ≤
      16*(∫⁻ z : G, ENNReal.ofReal (‖z‖^2) ∂(Λ.prod (stdGaussian X)).prod (stdGaussian A)) := by
  let ρ := (Λ.prod (stdGaussian X)).prod (stdGaussian A)
  have hF : Measurable (fun y : X × A => ENNReal.ofReal (‖y‖^2)) := by fun_prop
  rw [VisitImpulseNativePhaseDraw.law,lintegral_map hF (draw_meas β e)]
  change (∫⁻ z : G, ENNReal.ofReal (‖draw β e z‖^2) ∂ρ) ≤ _
  rw [← lintegral_const_mul' 16 _ (by norm_num)]
  apply lintegral_mono
  intro z
  have h := pow_le_pow_left₀ (norm_nonneg _) (draw_bound hb hβ e he z) 2
  calc
    _ ≤ ENNReal.ofReal ((4*‖z‖)^2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [mul_pow, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4^2)]
      norm_num

end
end ColdStartV13.VisitImpulseNativePhaseDrawBound
#print axioms ColdStartV13.VisitImpulseNativePhaseDrawBound.draw_bound
#print axioms ColdStartV13.VisitImpulseNativePhaseDrawBound.phase_square
