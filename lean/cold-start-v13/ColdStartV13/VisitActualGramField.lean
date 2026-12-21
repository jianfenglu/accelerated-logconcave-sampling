import ColdStartV13.VisitGramReweight
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The physical Gram field and its differentiated reweight are admissible
smooth tests. Gram entries and derivatives are of the actual field. -/
namespace ColdStartV13.VisitActualGramField
open Filter Set Finset ContinuousLinearMap Real
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitGramReweight
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def starL : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
  (ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem starL_apply (L : E →L[ℝ] F) : starL L = L.adjoint := rfl

theorem actual_gram_contDiff {n : ℕ∞ω} (R : X → E →L[ℝ] F)
    (hR : ContDiff ℝ n R) : ContDiff ℝ n (fun x => gram (R x)) := by
  exact ((starL (E:=E) (F:=F)).contDiff.comp hR).clm_comp hR

omit [NormedSpace ℝ X] in
theorem actual_gram_compact_support (R : X → E →L[ℝ] F) (hRc : HasCompactSupport R) :
    HasCompactSupport (fun x => gram (R x)) := by
  apply hRc.mono
  intro x hx
  change gram (R x) ≠ 0 at hx
  intro he
  exact hx (by simp [gram,he])

theorem actual_gram_jet (R : X → E →L[ℝ] F) (x : X) (z : X)
    (hR : DifferentiableAt ℝ R x) :
    fderiv ℝ (fun y => gram (R y)) x z =
      gramDerivative (R x) (fderiv ℝ R x z) := by
  have hAdj := (starL (E:=E) (F:=F)).hasFDerivAt.comp x hR.hasFDerivAt
  have h := (hAdj.clm_comp hR.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => gram (R y)) x = _ at h
  rw [h]
  rfl

theorem gram_reweight_contDiff {n : ℕ∞ω} (h r : X → ℝ)
    (hh : ContDiff ℝ n h) (hr : ContDiff ℝ n r) (hr0 : ∀ x, 0 < r x) :
    ContDiff ℝ n (fun x => h x / r x^2) :=
  hh.div (hr.pow 2) (fun x => pow_ne_zero 2 (hr0 x).ne')

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem gram_reweight_pos (h r : X → ℝ) (hh0 : ∀ x, 0 < h x) (hr0 : ∀ x, 0 < r x) :
    ∀ x, 0 < h x / r x^2 :=
  fun x => div_pos (hh0 x) (pow_pos (hr0 x) 2)

theorem actual_reweight_score (h r : X → ℝ) (x z : X)
    (hh : DifferentiableAt ℝ h x) (hr : DifferentiableAt ℝ r x)
    (h₀ : 0 < h x) (r₀ : 0 < r x) :
    fderiv ℝ (fun y => Real.log (h y/r y^2)) x z =
      fderiv ℝ (fun y => Real.log (h y)) x z - (2/r x)*fderiv ℝ r x z := by
  have he : (fun y => Real.log (h y/r y^2)) =ᶠ[𝓝 x]
      (fun y => Real.log (h y)-2*Real.log (r y)) := by
    have hp : ∀ᶠ y in 𝓝 x, 0 < h y := hh.continuousAt.eventually (lt_mem_nhds h₀)
    have hq : ∀ᶠ y in 𝓝 x, 0 < r y := hr.continuousAt.eventually (lt_mem_nhds r₀)
    filter_upwards [hp,hq] with y hy hz
    rw [Real.log_div hy.ne' (pow_ne_zero 2 hz.ne'),Real.log_pow]
    norm_num
  have hH := HasFDerivAt.log hh.hasFDerivAt h₀.ne'
  have hR := HasFDerivAt.log hr.hasFDerivAt r₀.ne'
  have hDiff := (hH.sub (hR.const_mul 2)).fderiv
  change fderiv ℝ (fun y => Real.log (h y)-2*Real.log (r y)) x = _ at hDiff
  rw [he.fderiv_eq,hDiff,hH.fderiv]
  simp only [sub_apply,smul_apply,smul_eq_mul]
  ring

end
end ColdStartV13.VisitActualGramField

open ColdStartV13.VisitActualGramField
#print axioms actual_gram_contDiff
#print axioms actual_gram_compact_support
#print axioms actual_gram_jet
#print axioms actual_reweight_score
