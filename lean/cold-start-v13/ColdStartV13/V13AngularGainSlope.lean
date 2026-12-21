import ColdStartV13.V13GainCAngularPath
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Original two-leg angular coefficient: all-order signed prefix recurrence

The endpoint radius is frozen at the evaluation point as in Appendix A.
Only the smoothness of the actual angular force-Jacobian path is a
separate input. The signed integration, slope jets and inverse
recurrence below are exact; this does not supply the Sobolev induction.
-/
namespace ColdStartV13.V13AngularPrefixJets
open Set Filter Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13GainCOrderedPhysical
open ColdStartV13.V13GainPhysicalC ColdStartV13.V13GainBoundedInverse
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_slope_scalar from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.includeBlock_norm_le from ColdStartV13.V13GainCOrderedPhysical
open scoped ContDiff Topology

noncomputable section
variable {ι : Type} [Fintype ι]
local notation "Dg" => V ι →L[ℝ] Joint (ι:=ι)
local notation "Bop" => Joint (ι:=ι) →L[ℝ] V ι
local notation "Jop" => Joint (ι:=ι) →L[ℝ] Joint (ι:=ι)

/-- Pure-z chart slope; the first jet is zero on the horizontal
leg except at the harmless common endpoint. This matches the
piecewise source at every time, including that endpoint. -/
theorem signed_slope_affine (r₀ R L t z w : ℝ) :
    orderedDg (ι:=ι) t (tilt R L w) r₀ =
     orderedDg t (tilt R L z) r₀ + (w-z) • orderedDg 0 (-(R^2/L)) r₀ := by
  have hv : signedSlope t (tilt R L w) true r₀ =
      signedSlope t (tilt R L z) true r₀ + (w-z)*signedSlope 0 (-(R^2/L)) true r₀ := by
    by_cases h : r₀ ∈ leg true
    · simp only [signedSlope,ite_true,indicator_of_mem h]
      unfold tilt
      ring
    · simp [signedSlope,h]
  have hf (u : ℝ) : signedSlope t u false r₀=signedSlope t 0 false r₀ := by
    simp [signedSlope]
  have h0 : signedSlope 0 (-(R^2/L)) false r₀=0 := by
    by_cases h : r₀ ∈ leg false <;> simp [signedSlope,h]
  simp only [orderedDg,Fintype.sum_bool,hv,hf (tilt R L w),hf (tilt R L z),h0]
  ext1 v
  simp only [add_apply,smul_apply,add_smul,mul_smul,zero_smul,add_zero]
  abel

private theorem vertical_slope_bound (c s : ℝ) :
    ‖orderedDg (ι:=ι) 0 c s‖≤|signedSlope 0 c true s| := by
  have hf : signedSlope 0 c false s=0 := by
    by_cases hs : s ∈ leg false <;> simp [signedSlope,hs]
  have he : orderedDg (ι:=ι) 0 c s =
      signedSlope 0 c true s • includeBlock (some true) := by
    ext1 v
    simp [orderedDg,hf]
  rw [he,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (ColdStartV13.V13GainCOrderedPhysical.includeBlock_norm_le (ι:=ι) (some true))
    (abs_nonneg _)).trans_eq (mul_one _)

/-- The derivative of the true signed slope costs ψ in absolute
time mass, not 1. In the manuscript ψ≤2ρ²/L, with ρ frozen. -/
theorem signed_slope_derivative_mass (R L : ℝ) :
    Integrable (fun s=>‖orderedDg (ι:=ι) 0 (-(R^2/L)) s‖) observationMeasure ∧
      (∫ s,‖orderedDg (ι:=ι) 0 (-(R^2/L)) s‖ ∂observationMeasure)≤|R^2/L| := by
  let c := -(R^2/L)
  obtain ⟨hi,hi'⟩:=ColdStartV13.V13GainCOrderedPhysical.ordered_slope_scalar 0 c true
  have hd : Integrable (orderedDg (ι:=ι) 0 c) observationMeasure :=
    hi.mono' (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas 0 c).aestronglyMeasurable
      (Eventually.of_forall (vertical_slope_bound (ι:=ι) c))
  exact ⟨hd.norm,((integral_mono hd.norm hi (vertical_slope_bound (ι:=ι) c)).trans
    (by simpa [c] using hi'.le))⟩

theorem signed_slope_derivative_frozen_mass {R L t θ : ℝ} (g : Geometry R L t θ) :
    ((radial t θ)^2)⁻¹ * (∫ s,‖orderedDg (ι:=ι) 0 (-(R^2/L)) s‖ ∂observationMeasure)
      ≤ 2/L := by
  have hL : 0<L := by linarith [g.precision]
  have hp : 0<radial t θ :=
    (div_pos g.ratio_pos (Real.sqrt_pos.mpr (by norm_num))).trans_le g.radial_bounds.2.1
  have hR : R^2≤2*(radial t θ)^2 := by
    have h := pow_le_pow_left₀
      (show 0≤R/Real.sqrt 2 from div_nonneg g.ratio_pos.le (Real.sqrt_nonneg _)) g.radial_bounds.2.1 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at h
    linarith
  have ha := (signed_slope_derivative_mass (ι:=ι) R L).2
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hL.le)] at ha
  calc
    _ ≤ ((radial t θ)^2)⁻¹*(R^2/L) :=
      mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (sq_nonneg _))
    _ = (R^2/(radial t θ)^2)/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hp)).mpr
      hR) hL.le

#print axioms signed_slope_derivative_frozen_mass
#print axioms signed_slope_affine
end
end ColdStartV13.V13AngularPrefixJets

