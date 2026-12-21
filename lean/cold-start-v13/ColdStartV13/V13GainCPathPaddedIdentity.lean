import ColdStartV13.V13GainCPathRowTypes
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


omit [DecidableEq ι] in
private theorem pad_endpoint_identity (j : Endo (Option Bool×ι))
    (h : V ι→L[ℝ]Joint (ι:=ι)) :
    skewRead j ((inj (ι:=ι)).comp h.adjoint) =
      j.comp ((padGain (inj (ι:=ι))).comp ((padGain h).adjoint.comp j.adjoint)) := by
  rw [pad_gain_adjoint,skewRead]
  ext1 v
  simp [comp_apply,padGain,inj,ColdStartV13.V13GainCPadding.proj]


set_option maxHeartbeats 220000 in
omit [DecidableEq ι] in
/-- This statement is only the actual square padding, at one fixed
input. It does not use an analytic or scheduling hypothesis. -/
private theorem padding_at (μ : Measure ℝ) (r : ℝ) (h : V ι→L[ℝ]Joint (ι:=ι))
    (dg : ℝ→V ι→L[ℝ]Joint (ι:=ι))
    (B : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι) (x : Joint (ι:=ι)) :
    let ds := fun s=>padGain (dg s)
    let P := fun s y=>prefixInverse μ r ds (fun t=>padRead (B y t)) s
    assembly μ r ((inj (ι:=ι)).comp h.adjoint) (padGain h) ds P
      (fun s y=>padPhysical (H y s)) x = coefficient μ r inj h dg (B x) (H x) := by
  intro ds P
  let Q := coefficient μ r (padGain (inj (ι:=ι))) (padGain h) ds
    (fun t=>padRead (B x t)) (fun t=>padPhysical (H x t))
  have he : assembly μ r ((inj (ι:=ι)).comp h.adjoint) (padGain h) ds P
      (fun s y=>padPhysical (H y s)) x = Q := by
    let U : Endo (Option Bool×ι) := r^2 •
      ∫ t,skewRead (P t x) (skew (padGain h) (ds t) (padPhysical (H x t))) ∂μ
    exact congrArg (fun a=>a+U) (pad_endpoint_identity (P 1 x) h)
  exact he.trans (pad_coefficient r (inj (ι:=ι)) h dg (B x) (H x))

set_option maxHeartbeats 220000 in
omit [DecidableEq ι] in
private theorem normalized_rect_at (r R L t θ : ℝ)
    (B : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι)
    (x : Joint (ι:=ι)) :
    coefficient observationMeasure r (inj (ι:=ι))
      ((((radial t θ)^2)⁻¹) • angularTangent R L) (orderedDg t θ) (B x) (H x) =
      originalAngularC r R L t θ B H x := by
  let c := (((radial t θ)^2)⁻¹)
  have h1 := coefficient_tangent_smul observationMeasure r c (inj (ι:=ι))
    (angularTangent R L) (orderedDg t θ) (B x) (H x)
  have h2 := coefficient_eq_true_angular_path observationMeasure r R L t θ
    (inj (ι:=ι)) (B x) (H x)
  exact h1.trans (congrArg (fun z : Endo (Option Bool×ι)=>c • z) h2)

set_option maxHeartbeats 220000 in
omit [DecidableEq ι] in
theorem padded_angular_identification {r R L t θ : ℝ}
    (B₀ : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H₀ : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι) :
    let ρ := radial t θ
    let μ := observationMeasure
    let dg := orderedDg (ι:=ι) t θ
    let Dg := fun s=>padGain (dg s)
    let B := fun s y=>padRead (B₀ y s)
    let H := fun s y=>padPhysical (H₀ y s)
    let J := fun s (y : Joint (ι:=ι))=>prefixInverse μ r Dg (fun t=>B t y) s
    let h := (ρ^2)⁻¹ • angularTangent (ι:=ι) R L
    let M := (inj (ι:=ι)).comp h.adjoint
    assembly μ r M (padGain h) Dg J H=originalAngularC r R L t θ B₀ H₀ := by
  intro ρ μ dg Dg B H J h M
  funext y
  exact (padding_at μ r h dg B₀ H₀ y).trans (normalized_rect_at r R L t θ B₀ H₀ y)

end
end ColdStartV13.V13GainCPathFromRows
