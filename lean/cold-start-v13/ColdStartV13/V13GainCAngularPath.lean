import ColdStartV13.V13GainCOrderedPhysical
import ColdStartV13.V13OrderedGainGeometry

/-!
# The true prefix angular tangent in the Appendix A C formula

The angular tangent is not constant on the vertical leg. Its
variable value and the vertical leg slope are parallel, so the
skew term vanishes there. On the horizontal leg the tangent
has already reached its terminal value. This proves the fixed-
tangent angular specialization is the genuine prefix expression,
without the corresponding (false) claim for an arbitrary parameter.
-/
namespace ColdStartV13.V13GainCAngularPath

open Set MeasureTheory Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowVolterra ColdStartV13.VisitGrid
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13OrderedGainGeometry

noncomputable section
variable {ι : Type} [Fintype ι]

/-- Actual angular derivative at each prefix of the ordered path. -/
def angularPrefixTangent (R L s : ℝ) : V ι→L[ℝ]Joint (ι:=ι) :=
  vertRamp s • angularTangent R L

theorem angularPrefixTangent_hasDeriv (R L t z : ℝ) (s : UnitInterval) :
    HasDerivAt (fun w=>orderedGain t (tilt R L w) true s •
      includeBlock (ι:=ι) (some true)) (angularPrefixTangent (ι:=ι) R L s) z := by
  have h := (angularTangent_hasDeriv (ι:=ι) R L z).const_smul (vertRamp (s:ℝ))
  have he : (fun w=>orderedGain t (tilt R L w) true s • includeBlock (ι:=ι) (some true)) =
      (fun w=>vertRamp (s:ℝ) • (tilt R L w • includeBlock (ι:=ι) (some true))) := by
    funext w
    change (tilt R L w * vertRamp (s:ℝ)) • includeBlock (ι:=ι) (some true) = _
    rw [smul_smul,mul_comm]
  rw [he]
  exact h

private theorem skew_parallel (h d : ℝ) (P : V ι→L[ℝ]Joint (ι:=ι)) (H : V ι→L[ℝ]V ι) :
    skew (h • P) (d • P) H=0 := by
  have hh : (h • P).adjoint=h • P.adjoint := by rw [map_smulₛₗ]; rfl
  have hd : (d • P).adjoint=d • P.adjoint := by rw [map_smulₛₗ]; rfl
  ext1 v
  simp [skew,hh,hd,smul_smul,mul_comm h d]

set_option maxHeartbeats 700000 in
/-- In the mixed term the true variable prefix tangent can be
replaced by the terminal angular tangent without altering the
operator, pointwise, including the common boundary of the legs. -/
theorem angular_skew_prefix_eq (R L t θ s : ℝ) (H : V ι→L[ℝ]V ι) :
    skew (angularPrefixTangent R L s) (orderedDg t θ s) H =
      skew (angularTangent R L) (orderedDg t θ s) H := by
  by_cases hs : 1/2≤s
  · unfold angularPrefixTangent vertRamp
    rw [min_eq_right (by linarith : 1≤2*s),one_smul]
  · have hf : s∉ColdStartV13.V13GainCOrderedPhysical.leg false := by
      intro hh
      exact hs (by exact hh.1)
    have he : signedSlope t θ false s=0 :=
      indicator_of_notMem hf _
    let P := includeBlock (ι:=ι) (some true)
    have hg : orderedDg (ι:=ι) t θ s = signedSlope t θ true s • P := by
      simp [orderedDg,he,P]; exact zero_smul ℝ (includeBlock (ι:=ι) (some false))
    rw [hg]
    change skew (vertRamp s • ((-(R^2/L)) • P)) (signedSlope t θ true s • P) H =
      skew ((-(R^2/L)) • P) (signedSlope t θ true s • P) H
    rw [smul_smul,skew_parallel,skew_parallel]

/-- The source expression with the genuine prefix-dependent
angular tangent is exactly the specialization already bounded.
No value or operator is changed by this identity. -/
theorem coefficient_eq_true_angular_path (μ : Measure ℝ) (r R L t θ : ℝ)
    (e₀ : V ι→L[ℝ]Joint (ι:=ι)) (B : ℝ→Joint (ι:=ι)→L[ℝ]V ι) (H : ℝ→V ι→L[ℝ]V ι) :
    let dg := orderedDg (ι:=ι) t θ
    let J := prefixInverse μ r dg B
    coefficient μ r e₀ (angularTangent R L) dg B H =
      (J 1).comp (e₀.comp ((angularPrefixTangent R L 1).adjoint.comp (J 1).adjoint)) +
        r^2 • ∫ s,skewRead (J s) (skew (angularPrefixTangent R L s) (dg s) (H s)) ∂μ := by
  intro dg J
  have he : angularPrefixTangent (ι:=ι) R L 1=angularTangent R L := by
    norm_num [angularPrefixTangent,vertRamp]
  have hEq (s : ℝ) : skew (angularPrefixTangent R L s) (dg s) (H s) =
      skew (angularTangent R L) (dg s) (H s) := angular_skew_prefix_eq R L t θ s (H s)
  rw [he]
  simp_rw [hEq]
  rfl

end
end ColdStartV13.V13GainCAngularPath
