import ColdStartV13.VisitTerminalBetaCompactTestBounds
import ColdStartV13.VisitTerminalBetaWeakVector
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

namespace ColdStartV13.VisitTerminalBetaCompactCEWeak
open Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section

variable {A X E : Type*} [m : MeasurableSpace A]
  [TopologicalSpace A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convert exact native scalar weak tests into one vector weak
transport with the same comap conditional expectation, without any
dimension factor. Feed the literal flat weak row theorem as hScalar. -/
theorem actual (μ : Measure A) [BorelSpace A] {m₁ : MeasurableSpace A}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (P : E→L[ℝ]X) (T : A→X) (hT : Continuous T)
    (g z : A→E) (hg : Integrable g μ) (hz : Integrable z μ)
    (φ : X→ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
    (hScalar : ∀ (q : E) (ψ : X→ℝ), ContDiff ℝ 1 ψ →
      (∃ K : ℝ,∀ x,‖ψ x‖≤K ∧ ‖fderiv ℝ ψ x‖≤K) →
      (∫x,ψ (T x)*inner ℝ q (g x) ∂μ)=
        (∫x,ψ (T x)*μ[fun y=>inner ℝ q (z y)|m₁] x ∂μ)) :
    (∫x,fderiv ℝ φ (T x) (P (g x)) ∂μ)=
      (∫x,fderiv ℝ φ (T x) (P (μ[z|m₁] x)) ∂μ) := by
  let : MeasurableSpace A := m
  let W := μ[z|m₁]
  obtain ⟨K,hK⟩ := (hφ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hs.fderiv (𝕜:=ℝ))
  have hK₀ : 0≤K := (norm_nonneg (fderiv ℝ φ 0)).trans (hK 0)
  have hM (i : Fin (Module.finrank ℝ E)) :
      AEStronglyMeasurable (fun x=>fderiv ℝ φ (T x) (P (b i))) μ :=
    (((hφ.continuous_fderiv (by norm_num)).comp hT).clm_apply continuous_const).aestronglyMeasurable
  have hBound (i : Fin (Module.finrank ℝ E)) (x : A) :
      ‖fderiv ℝ φ (T x) (P (b i))‖≤K*‖P‖ := by
    apply ((fderiv ℝ φ (T x)).le_opNorm _).trans
    apply mul_le_mul (hK _) _ (norm_nonneg _) hK₀
    simpa only [b.norm_eq_one,mul_one] using P.le_opNorm (b i)
  apply VisitTerminalBetaWeakVector.actual μ b P T φ g W hg integrable_condExp (K*‖P‖) hM hBound
  intro i
  let ψ := fun y=>fderiv ℝ φ y (P (b i))
  obtain ⟨hψ,_,hψK⟩ := VisitTerminalBetaCompactTestBounds.directional hφ hs (P (b i))
  have h := hScalar (b i) ψ hψ hψK
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [(innerSL ℝ (b i)).comp_condExp_comm (m:=m₁) hz] with x hx
  change ψ (T x)*μ[fun y=>inner ℝ (b i) (z y)|m₁] x=ψ (T x)*inner ℝ (b i) (W x)
  exact congrArg (fun a : ℝ=>ψ (T x)*a) hx.symm

end
end ColdStartV13.VisitTerminalBetaCompactCEWeak
#print axioms ColdStartV13.VisitTerminalBetaCompactCEWeak.actual
