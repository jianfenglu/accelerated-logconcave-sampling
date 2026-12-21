import ColdStartV13.VisitTerminalProjectedLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
namespace ColdStartV13.VisitTerminalWeightedRows
open MeasureTheory
open ColdStartV13.VisitTerminalProjectedLaw
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [mS : MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V]
 [InnerProductSpace ℝ V] [CompleteSpace V]
/-- Keep the Hessian square root at its actual retained position; Jensen does not replace
it by an operator-norm bound. -/
theorem pull (μ : Measure A) [IsFiniteMeasure μ] (T : A→S) (F : A→V)
    (K : S→(V→L[ℝ]E)) (hK : StronglyMeasurable K)
    (hF : Integrable F μ) (hFK : Integrable (fun a=>K (T a) (F a)) μ) :
    cost μ T (fun a=>K (T a) (F a)) =
      ∫ a,‖K (T a) (μ[F | mS.comap T] a)‖^2 ∂μ := by
  have H : StronglyMeasurable[mS.comap T] (K ∘ T) :=
    hK.comp_measurable (Measurable.of_comap_le le_rfl)
  have hKp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.id ℝ (V→L[ℝ] E)) H hFK hF
  unfold cost
  exact integral_congr_ae (hKp.mono (fun _ h=>congrArg (fun z:E=>‖z‖^2) h))
theorem linear (μ : Measure A) [IsFiniteMeasure μ] (T : A→S) (F₁ F₂ : A→E)
    (h₁ : Integrable F₁ μ) (h₂ : Integrable F₂ μ) (a b : ℝ) :
    μ[fun z=>a • F₁ z+b • F₂ z | mS.comap T] =ᵐ[μ]
      fun z=>a • μ[F₁|mS.comap T] z+b • μ[F₂|mS.comap T] z := by
  have ha := condExp_add (m:=mS.comap T) (h₁.smul a) (h₂.smul b)
  exact ha.trans ((condExp_smul a F₁ _).add (condExp_smul b F₂ _))
theorem native_split (μ : Measure A) [IsFiniteMeasure μ] (T : A→S) (hT : Measurable T)
    (F G : A→E) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (b : ℝ) :
    cost μ T (fun z=>F z+b • G z) ≤ 2*cost μ T F+2*b^2*cost μ T G := by
  have hp := linear μ T F G (hF.integrable (by norm_num)) (hG.integrable (by norm_num)) 1 b
  simp only [one_smul] at hp
  have hF' := OUProjection.memLp_condExp hT.comap_le hF
  have hG' := OUProjection.memLp_condExp hT.comap_le hG
  have hFG := OUProjection.memLp_condExp hT.comap_le (hF.add (hG.const_smul b))
  have hF2 := hF'.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hG2 := hG'.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hFG2 := hFG.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have he (x y:E) : ‖x+b • y‖^2≤2*‖x‖^2+(2*b^2)*‖y‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (b • y)) 2
    rw [norm_smul,Real.norm_eq_abs] at h
    calc
      _≤(‖x‖+|b| *‖y‖)^2 := h
      _≤2*‖x‖^2+2*(|b| *‖y‖)^2 := by nlinarith only [sq_nonneg (‖x‖-|b| *‖y‖)]
      _=_ := by rw [mul_pow,sq_abs]; ring
  unfold cost
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hF2.const_mul 2) (hG2.const_mul (2*b^2))]
  apply integral_mono_ae hFG2 ((hF2.const_mul 2).add (hG2.const_mul (2*b^2)))
  filter_upwards [hp] with z hz
  change ‖μ[fun a=>F a+b • G a | mS.comap T] z‖^2≤_
  rw [hz]
  exact he _ _
end
end ColdStartV13.VisitTerminalWeightedRows
#print axioms ColdStartV13.VisitTerminalWeightedRows.pull
#print axioms ColdStartV13.VisitTerminalWeightedRows.native_split
