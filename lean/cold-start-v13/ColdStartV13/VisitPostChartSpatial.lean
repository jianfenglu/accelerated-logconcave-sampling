import ColdStartV13.VisitPostChartNative
import Mathlib.Analysis.Calculus.Gradient.Basic
namespace ColdStartV13.VisitPostChartSpatial
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp Set
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitArrayConditioning
open scoped ENNReal Gradient
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => X×E

omit [FiniteDimensional ℝ E] in
theorem factor (g:S→ℝ) (hg:Differentiable ℝ g) (hp:∀z,0<g z) (J:X→ℝ) (hJ:Differentiable ℝ J)
    (z:S) (b:X) (c:ℝ) :
    let y:=z.1-b
    let rel := fun x=>Real.log (g (x+b,z.2))+J x+c
    ‖gradient rel y-gradient J y‖≤‖absScore g z‖ := by
  intro y rel
  let : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L := ContinuousLinearMap.inl ℝ X E
  have hA : HasFDerivAt (fun x:X=>(x+b,z.2)) L y := by
    exact ((hasFDerivAt_id y).add_const b).prodMk (hasFDerivAt_const _ _)
  have he : (y+b,z.2)=z := by simp [y]
  have hlog := ((hg.log (fun u=>(hp u).ne')) (y+b,z.2)).hasFDerivAt.comp y hA
  have hRel := ((hlog.add (hJ y).hasFDerivAt).add_const c).fderiv
  change ‖(toDual ℝ X).symm (fderiv ℝ rel y)-(toDual ℝ X).symm (fderiv ℝ J y)‖≤_
  rw [←map_sub,(show fderiv ℝ rel y=_ from hRel),add_sub_cancel_right,LinearIsometryEquiv.norm_map,he]
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
  exact ((absScore g z).opNorm_comp_le L).trans ((mul_le_of_le_one_right (absScore g z).opNorm_nonneg hL))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
omit [BorelSpace X] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem absolute_fourth (μ : Measure S) (g:S→ℝ) (hg:Differentiable ℝ g) (hp:∀z,0<g z)
    (J:E→X→ℝ) (hJ:∀e,Differentiable ℝ (J e)) (b:E→X) (c:E→ℝ) :
    let score := fun z:S=>gradient (fun x=>Real.log (g (x+b z.2,z.2))+J z.2 x+c z.2) (z.1-b z.2)-gradient (J z.2) (z.1-b z.2)
    (∫⁻z,ENNReal.ofReal (‖score z‖^4) ∂μ)≤fourth μ g := by
  intro S₀;apply lintegral_mono;intro z
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (factor g hg hp (J z.2) (hJ z.2) z (b z.2) (c z.2)) _)
end
end ColdStartV13.VisitPostChartSpatial
#print axioms ColdStartV13.VisitPostChartSpatial.absolute_fourth

