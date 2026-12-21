import ColdStartV13.V13GainCFirstPrefix
import ColdStartV13.V13GainCFirstIntegrand
import ColdStartV13.V13GainCPadding
import ColdStartV13.V13GainCAngularPath

/-! Exact angular C spatial derivative from its actual B and H rows. -/
namespace ColdStartV13.V13GainCPathFromRows

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13GainCAngularPath
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstPrefix ColdStartV13.V13GainCFirstMeas
open ColdStartV13.V13GainCFirstIntegrand ColdStartV13.V13GainCFirstAssemble
open ColdStartV13.V13GainBoundedInverse ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The literal source coefficient on both prefix legs, normalized by ρ².
The proof only makes an exact algebraic rewrite of its angular tangent. -/
def originalAngularC (r R L t θ : ℝ)
    (B : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι)
    (x : Joint (ι:=ι)) : Endo (Option Bool×ι) :=
  let dg := orderedDg (ι:=ι) t θ
  let J := prefixInverse observationMeasure r dg (B x)
  (((radial t θ)^2)⁻¹) •
    ((J 1).comp ((inj (ι:=ι)).comp ((angularPrefixTangent R L 1).adjoint.comp (J 1).adjoint)) +
      r^2 • ∫ s,skewRead (J s) (skew (angularPrefixTangent R L s) (dg s) (H x s)) ∂observationMeasure)

/-- Strong measurability and dimensional cut controls on the primitive
B=wrapped DQ and H=physical Hessian rows. Existence from the source
certificates is a separate unconditionally verified branch. -/
structure AngularRows (a r ρ : ℝ)
    (B : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι) : Prop where
  b_diff : ∀ s,Differentiable ℝ (fun y=>padRead (B y s))
  b_norm : ∀ s y,‖padRead (B y s)‖≤32*a*r
  b_cut : ∀ s y,firstCuts ρ (fun z=>padRead (B z s)) y (2048*a*r)
  b_derivative : ∀ s y,‖fderiv ℝ (fun z=>padRead (B z s)) y‖≤2048*a*r/ρ
  b_meas : ∀ y,StronglyMeasurable (fun s=>padRead (B y s))
  b_derivative_meas : ∀ y,StronglyMeasurable (fun s=>fderiv ℝ (fun z=>padRead (B z s)) y)
  h_diff : ∀ s,Differentiable ℝ (fun y=>padPhysical (H y s))
  h_norm : ∀ s y,‖padPhysical (H y s)‖≤a
  h_cut : ∀ s y,firstCuts ρ (fun z=>padPhysical (H z s)) y (24*a)
  h_meas : ∀ y,StronglyMeasurable (fun s=>padPhysical (H y s))
  h_derivative_meas : ∀ y,StronglyMeasurable (fun s=>fderiv ℝ (fun z=>padPhysical (H z s)) y)


end
end ColdStartV13.V13GainCPathFromRows
