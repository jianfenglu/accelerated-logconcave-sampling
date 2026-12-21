import ColdStartV13.V13GainCAngularPath
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The angular signed skew coefficient has no vertical contribution.
This is a pointwise cancellation, so it remains true on every
parameter slice and before taking parameter jets. -/
namespace ColdStartV13.V13AngularHorizontalSkew
open Set MeasureTheory Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.V13GainCAngularPath
open private ColdStartV13.V13GainCAngularPath.skew_parallel from ColdStartV13.V13GainCAngularPath
open private ColdStartV13.V13GainPhysicalC.skew_norm from ColdStartV13.V13GainPhysicalC
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.V13OrderedGainGeometry (orderedGain)
open scoped ContDiff

noncomputable section
variable {ι : Type} [Fintype ι]
local notation "Dg" => V ι →L[ℝ] Joint (ι:=ι)
local notation "Hessian" => V ι →L[ℝ] V ι
local notation "Jop" => Joint (ι:=ι) →L[ℝ] Joint (ι:=ι)
private local instance : NormedAddCommGroup Jop := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Jop := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup Hessian := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Hessian := ContinuousLinearMap.toNormedSpace

/-- The actual signed skew operator is horizontal-only, at all
prefix times. The same equation holds even at the shared boundary
where both indexed legs contain the point. -/
theorem original_angular_skew_horizontal (R L t θ s : ℝ) (H : Hessian) :
    skew (angularPrefixTangent R L s) (orderedDg t θ s) H =
      skew (angularTangent (ι:=ι) R L) (orderedDg t 0 s) H := by
  rw [angular_skew_prefix_eq]
  let Pg := includeBlock (B:=Option Bool) (ι:=ι) (some true)
  let Ph := includeBlock (B:=Option Bool) (ι:=ι) (some false)
  have hz : signedSlope t 0 true s=0 := by
    by_cases hs : s ∈ leg true <;> simp [signedSlope,hs]
  have he : signedSlope t θ false s=signedSlope t 0 false s := by
    simp [signedSlope]
  have hadd (h f g : Dg) : skew h (f+g) H=skew h f H+skew h g H := by
    unfold skew
    rw [map_add,comp_add,comp_add,add_comp]
    abel
  rw [show orderedDg (ι:=ι) t θ s = signedSlope t θ true s • Pg +
    signedSlope t θ false s • Ph from by
      change (∑ b : Bool, signedSlope t θ b s • includeBlock (some b))=_
      rw [Fintype.sum_bool]]
  rw [hadd,show angularTangent (ι:=ι) R L=(-(R^2/L)) • Pg from rfl,
    ColdStartV13.V13GainCAngularPath.skew_parallel,zero_add,he]
  have hf : orderedDg (ι:=ι) t 0 s = signedSlope t 0 false s • Ph := by
    ext1 v
    simp [orderedDg,hz,Ph]
  rw [hf]

/-- When the endpoint scale is frozen, the remaining skew insertion
is a fixed linear map of the physical Hessian. -/
def horizontalSkewCLM (R L t s : ℝ) : Hessian→L[ℝ]Jop :=
  let h := angularTangent (ι:=ι) R L
  let d := orderedDg (ι:=ι) t 0 s
  ((compL ℝ (Joint (ι:=ι)) (V ι) (Joint (ι:=ι))) h).comp
    ((compL ℝ (Joint (ι:=ι)) (V ι) (V ι)).flip d.adjoint) -
  ((compL ℝ (Joint (ι:=ι)) (V ι) (Joint (ι:=ι))) d).comp
    ((compL ℝ (Joint (ι:=ι)) (V ι) (V ι)).flip h.adjoint)

theorem horizontalSkewCLM_coeff (R L t s : ℝ) (H : Hessian) :
    horizontalSkewCLM (ι:=ι) R L t s H =
      skew (angularTangent (ι:=ι) R L) (orderedDg t 0 s) H := rfl

/-- Exact pure-z derivatives of the skew integrand before sandwiching
by J. All positive derivative order falls on the actual physical
Hessian, not on a changing vertical slope. -/
theorem original_angular_skew_jet (R L t z s : ℝ) (n : ℕ) (H : ℝ→Hessian)
    (hH : ContDiffAt ℝ (n:ℕ∞ω) H z) :
    iteratedDeriv n (fun w=>skew (angularPrefixTangent R L s) (orderedDg t (tilt R L w) s) (H w)) z =
      skew (angularTangent (ι:=ι) R L) (orderedDg t 0 s) (iteratedDeriv n H z) := by
  let T := horizontalSkewCLM (ι:=ι) R L t s
  have he : (fun w=>skew (angularPrefixTangent R L s) (orderedDg t (tilt R L w) s) (H w))=T ∘ H :=
    funext (fun w=>(original_angular_skew_horizontal R L t (tilt R L w) s (H w)).trans
      (horizontalSkewCLM_coeff R L t s (H w)).symm)
  rw [he,iteratedDeriv_eq_iteratedFDeriv,T.iteratedFDeriv_comp_left hH le_rfl]
  rfl

/-- The frozen width gives a dimension-free envelope on every
pure angular skew jet. No derivatives of the width are used. -/
theorem original_angular_skew_jet_frozen_norm {R L t z : ℝ} (s : ℝ) (n : ℕ)
    (g : Geometry R L t (tilt R L z)) (H : ℝ→Hessian)
    (hH : ContDiffAt ℝ (n:ℕ∞ω) H z) :
    ‖((radial t (tilt R L z))^2)⁻¹ •
      iteratedDeriv n (fun w=>skew (angularPrefixTangent R L s)
        (orderedDg t (tilt R L w) s) (H w)) z‖ ≤
      (4/L)*‖iteratedDeriv n H z‖*‖orderedDg (ι:=ι) t 0 s‖ := by
  let hh := angularTangent (ι:=ι) R L
  let d := orderedDg (ι:=ι) t 0 s
  let K := iteratedDeriv n H z
  let b := ((radial t (tilt R L z))^2)⁻¹
  have ha : (b • hh).adjoint=b • hh.adjoint := by rw [map_smulₛₗ]; rfl
  have he : skew (b • hh) d K = b • skew hh d K := by
    ext1 v
    simp [skew,ha,smul_sub]
  rw [original_angular_skew_jet R L t z s n H hH]
  change ‖b • skew hh d K‖≤(4/L)*‖K‖*‖d‖
  rw [← he]
  exact (ColdStartV13.V13GainPhysicalC.skew_norm (b • hh) d K (norm_nonneg _) le_rfl
    (angularTangent_norm (ι:=ι) g)).trans_eq (by ring)

/-- Exact θ² dependence of the manuscript's signed center kernel.
This is the kernel itself, not a check on one scalar test. In
particular its angular regularity need not be assumed when a
varying-width fixed-point theorem is applied. -/
theorem original_center_kernel_angular_poly (r t θ i s : ℝ) :
    let K := fun v w=>gainKernel (fun j=>-(r^2) • orderedGain v w j) (V13OrderedGainGeometry.slope v w)
    K t θ i s = K t 0 i s+θ^2*K 0 1 i s := by
  intro K
  let p := projIcc (0:ℝ) 1 zero_le_one i
  by_cases hp : s ∈ Icc (0:ℝ) (p:ℝ)
  · by_cases hV : s ∈ V13OrderedGainGeometry.leg true <;>
      by_cases hH : s ∈ V13OrderedGainGeometry.leg false <;>
      simp [K,gainKernel,prefixWeight,p,hp,V13OrderedGainGeometry.slope,hV,hH,
        orderedGain,ContinuousMap.smul_apply,smul_eq_mul] <;> ring
  · simp [K,gainKernel,prefixWeight,p,hp]

#print axioms original_angular_skew_horizontal
#print axioms original_angular_skew_jet_frozen_norm
#print axioms original_center_kernel_angular_poly
end
end ColdStartV13.V13AngularHorizontalSkew

