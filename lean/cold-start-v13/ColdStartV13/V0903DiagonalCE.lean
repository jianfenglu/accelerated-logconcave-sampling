import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

namespace ColdStartV13.V0903DiagonalCE
open MeasureTheory
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On the actual observation sigma algebra, the velocity in β is
2 P z − w/β. The coefficients are tied by the literal precision relation;
the projection need not factor through an independent Gaussian. -/
theorem actual (μ : Measure Ω) (m : MeasurableSpace Ω) (Z F : Ω→E)
    (hZ : Integrable Z μ) (hF : Integrable F μ)
    {b p : ℝ} (hp : 0<p) (hb : 0<b) (h : b^2=p/(1+p)) :
    let W := fun z=>b • (Z z+(1+1/p) • F z)
    μ[(fun z=>Z z-(b^2)⁻¹ • F z)|m]=ᵐ[μ]
      fun z=>(2:ℝ) • μ[Z|m] z-b⁻¹ • μ[W|m] z := by
  intro W
  have hc : (b^2)⁻¹=1+1/p := by
    rw [h]
    field_simp [hp.ne',show 1+p≠0 by linarith]
    ring
  have hW : Integrable W μ := (hZ.add (hF.smul (1+1/p))).smul b
  have ev : (fun z=>Z z-(b^2)⁻¹ • F z)=(2:ℝ) • Z-b⁻¹ • W := by
    funext z
    change Z z-(b^2)⁻¹ • F z=(2:ℝ) • Z z-b⁻¹ • (b • (Z z+(1+1/p) • F z))
    rw [smul_smul,inv_mul_cancel₀ hb.ne',one_smul,hc,two_smul]
    abel
  rw [ev]
  filter_upwards [condExp_sub (hZ.smul (2:ℝ)) (hW.smul b⁻¹) m,
    condExp_smul (μ:=μ) (2:ℝ) Z m, condExp_smul (μ:=μ) b⁻¹ W m] with z hs ha hb'
  exact hs.trans (congrArg₂ (·-·) ha hb')

end
end ColdStartV13.V0903DiagonalCE
#print axioms ColdStartV13.V0903DiagonalCE.actual
