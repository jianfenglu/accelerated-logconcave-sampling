import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod

namespace ColdStartV13.VisitRetainedWeightJensen
open MeasureTheory Filter InnerProductSpace ContinuousLinearMap
open scoped ENNReal MeasureTheory RealInnerProductSpace
noncomputable section

variable {Ω E F : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A retained linear weight commutes with projection even when the
operator itself is unbounded. Only the weighted mark needs a second moment. -/
theorem retained_weighted_mark {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (R : Ω → E →L[ℝ] F) (hR : StronglyMeasurable[m] R)
    (w lo : Ω → E) (hw : Integrable w μ)
    (hRw : MemLp (fun q => R q (w q)) 2 μ)
    (θ : ℝ) (hθ : |θ| ≤ 1)
    (hProj : lo =ᵐ[μ] fun q => θ • μ[w | m] q) :
    Integrable (fun q => ‖R q (lo q)‖^2) μ ∧
    (∫ q, ‖R q (lo q)‖^2 ∂μ) ≤ ∫ q, ‖R q (w q)‖^2 ∂μ := by
  let g : Ω → F := fun q => R q (w q)
  let L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hPull : μ[g | m] =ᵐ[μ] fun q => R q (μ[w | m] q) :=
    condExp_bilin_of_stronglyMeasurable_left L hR (hRw.integrable (by norm_num)) hw
  have he : (fun q => R q (lo q)) =ᵐ[μ] fun q => θ • μ[g | m] q := by
    filter_upwards [hPull,hProj] with q hq₁ hq₂
    rw [hq₂, map_smul, hq₁]
  have hlp : MemLp (fun q => R q (lo q)) 2 μ := by
    have hC : MemLp μ[g | m] 2 μ := hRw.condExp (by norm_num)
    exact (hC.const_smul θ).ae_eq he.symm
  have hI : Integrable (fun q => ‖R q (lo q)‖^2) μ := hlp.integrable_norm_pow (by norm_num)
  have h₂ : Integrable (fun q => ‖μ[g | m] q‖^2) μ :=
    (hRw.condExp (m:=m) (by norm_num)).integrable_norm_pow (by norm_num)
  have hJ : (∫ q, ‖μ[g | m] q‖^2 ∂μ) ≤ ∫ q, ‖g q‖^2 ∂μ := by
    have hPow : Integrable (fun q => ‖g q‖ ^ (2 : ℝ)) μ := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl]
      simp only [Real.rpow_natCast]
      exact hRw.integrable_norm_pow (by norm_num)
    have h := integral_norm_condExp_rpow_le (m:=m) (show (1:ℝ) ≤ 2 by norm_num) hPow
    rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl] at h
    simpa only [Real.rpow_natCast] using h
  refine ⟨hI, (integral_mono_ae hI h₂ ?_).trans hJ⟩
  filter_upwards [he] with q hq
  rw [hq,norm_smul,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hθ) 2

/-- Fixed-weight contraction integrates over the unit lower window. This
form keeps the actual higher measure independent of the lower precision. -/
theorem unit_window_retained_weight {P : Type*} [MeasurableSpace P]
    (ρ : Measure P) [IsProbabilityMeasure ρ]
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (R : Ω → E →L[ℝ] F) (w : Ω → E) (hw : Integrable w μ)
    (hRw : MemLp (fun q => R q (w q)) 2 μ)
    (lo : P × Ω → E) (hlo : StronglyMeasurable (fun z => R z.2 (lo z)))
    (M : P → MeasurableSpace Ω) (θ : P → ℝ)
    (hR : ∀ᵐ p ∂ρ, StronglyMeasurable[M p] R)
    (hθ : ∀ᵐ p ∂ρ, |θ p| ≤ 1)
    (hProj : ∀ᵐ p ∂ρ, (fun q => lo (p,q)) =ᵐ[μ] fun q => θ p • μ[w | M p] q) :
    Integrable (fun z => ‖R z.2 (lo z)‖^2) (ρ.prod μ) ∧
    (∫ z, ‖R z.2 (lo z)‖^2 ∂ρ.prod μ) ≤ ∫ q, ‖R q (w q)‖^2 ∂μ := by
  let D : P × Ω → ℝ := fun z => ‖R z.2 (lo z)‖^2
  let B : ℝ := ∫ q, ‖R q (w q)‖^2 ∂μ
  have hD : StronglyMeasurable D := hlo.norm.pow 2
  have hN (z : P × Ω) : 0 ≤ D z := sq_nonneg _
  have hs : ∀ᵐ p ∂ρ, Integrable (fun q => D (p,q)) μ ∧ (∫ q, D (p,q) ∂μ) ≤ B := by
    filter_upwards [hR,hθ,hProj] with p hpR hpθ hp
    exact retained_weighted_mark R hpR w _ hw hRw (θ p) hpθ hp
  have hN' : ∀ᵐ p ∂ρ, 0 ≤ ∫ q, D (p,q) ∂μ :=
    .of_forall fun p => integral_nonneg (fun q => hN (p,q))
  have hNI : Integrable (fun p => ∫ q, D (p,q) ∂μ) ρ := by
    apply (integrable_const B).mono' (hD.integral_prod_right').aestronglyMeasurable
    filter_upwards [hs,hN'] with p hp hpn
    rw [Real.norm_of_nonneg hpn]
    exact hp.2
  have hI : Integrable D (ρ.prod μ) := by
    apply (integrable_prod_iff hD.aestronglyMeasurable).2
    refine ⟨hs.mono fun p hp => hp.1, ?_⟩
    simpa only [Real.norm_of_nonneg (hN _)] using hNI
  refine ⟨hI, ?_⟩
  rw [integral_prod D hI]
  calc
    _ ≤ ∫ _ : P, B ∂ρ := integral_mono_ae hNI (integrable_const B) (hs.mono fun p hp => hp.2)
    _ = B := by simp

/-- The entire differentiated matrix energy contracts at once. No
coordinate count is lost: sum the individual Jensen inequalities. -/
theorem unit_window_retained_gram {P I : Type*} [MeasurableSpace P] [Fintype I]
    (ρ : Measure P) [IsProbabilityMeasure ρ]
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (DN : Ω → I → F →L[ℝ] E) (w : Ω → E) (hw : Integrable w μ)
    (hRw : ∀ i, MemLp (fun q => (DN q i).adjoint (w q)) 2 μ)
    (lo : P × Ω → E)
    (hlo : ∀ i, StronglyMeasurable (fun z => (DN z.2 i).adjoint (lo z)))
    (M : P → MeasurableSpace Ω) (θ : P → ℝ)
    (hR : ∀ i, ∀ᵐ p ∂ρ, StronglyMeasurable[M p] (fun q => (DN q i).adjoint))
    (hθ : ∀ᵐ p ∂ρ, |θ p| ≤ 1)
    (hProj : ∀ᵐ p ∂ρ, (fun q => lo (p,q)) =ᵐ[μ] fun q => θ p • μ[w | M p] q) :
    Integrable (fun z => ∑ i, inner ℝ ((DN z.2 i) ((DN z.2 i).adjoint (lo z))) (lo z)) (ρ.prod μ) ∧
    (∫ z, ∑ i, inner ℝ ((DN z.2 i) ((DN z.2 i).adjoint (lo z))) (lo z) ∂ρ.prod μ) ≤
      ∫ q, ∑ i, inner ℝ ((DN q i) ((DN q i).adjoint (w q))) (w q) ∂μ := by
  have hE (D : F →L[ℝ] E) (y : E) :
      inner ℝ (D (D.adjoint y)) y = ‖D.adjoint y‖^2 := by
    rw [← D.adjoint_inner_right, real_inner_self_eq_norm_sq]
  simp_rw [hE]
  have hS (i : I) :=
    unit_window_retained_weight ρ (fun q => (DN q i).adjoint) w hw (hRw i)
      lo (hlo i) M θ (hR i) hθ hProj
  have hI (i : I) : Integrable (fun q => ‖(DN q i).adjoint (w q)‖^2) μ :=
    (hRw i).integrable_norm_pow (by norm_num)
  refine ⟨integrable_finsetSum _ (fun i _ => (hS i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hS i).1), integral_finsetSum _ (fun i _ => hI i)]
  exact Finset.sum_le_sum (fun i _ => (hS i).2)

end
end ColdStartV13.VisitRetainedWeightJensen
