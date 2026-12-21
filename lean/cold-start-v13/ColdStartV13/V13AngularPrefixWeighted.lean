import ColdStartV13.V13AngularPrefixDerivative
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

private local instance : NormedAddCommGroup Jop := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Jop := ContinuousLinearMap.toNormedSpace

/-- The positive angular prefix jets have the actual frozen-scale
bound before the Sobolev argument is applied to the force jets. -/
theorem signed_prefix_angular_frozen_cap {R L t z r s : ℝ} (n : ℕ)
    (g : Geometry R L t (tilt R L z))
    (ht : |t|≤1) (hθ : |tilt R L z|≤1)
    (B : ℝ→C(UnitInterval,Bop)) (hB : ContDiffAt ℝ (n+1:ℕ) B z) :
    ‖iteratedDeriv (n+1)
      (fun w=>prefixOperator observationMeasure r (orderedDg t (tilt R L w))
        (extend (B w)) s) z‖ ≤
      2 * |r| * ‖iteratedDeriv (n+1) B z‖ +
      (n+1:ℝ)*(2/L)*(radial t (tilt R L z))^2 * |r| * ‖iteratedDeriv n B z‖ := by
  let ρ := radial t (tilt R L z)
  have hρ : 0<ρ :=
    (div_pos g.ratio_pos (Real.sqrt_pos.mpr (by norm_num))).trans_le g.radial_bounds.2.1
  obtain ⟨hi₀,hM₀⟩ := ordered_dg_mass (ι:=ι) t (tilt R L z) ht hθ
  obtain ⟨hi₁,_⟩ := signed_slope_derivative_mass (ι:=ι) R L
  have hM₁ : (∫ u,‖orderedDg (ι:=ι) 0 (-(R^2/L)) u‖ ∂observationMeasure)≤(2/L)*ρ^2 := by
    have hM := signed_slope_derivative_frozen_mass (ι:=ι) g
    rwa [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hρ)] at hM
  have hcap' (k : ℕ) (dg : ℝ→Dg) (hm : StronglyMeasurable dg)
      (hi : Integrable (norm ∘ dg) observationMeasure) (M : ℝ)
      (hM : (∫ u,‖dg u‖ ∂observationMeasure)≤M) :
      ‖prefixOperator observationMeasure r dg (extend (iteratedDeriv k B z)) s‖ ≤
        |r| * ‖iteratedDeriv k B z‖*M := by
    have hsm := path_comp_integrable dg hm (show Integrable (norm ∘ dg) (observationMeasure.restrict (Iic s)) from hi.restrict) (iteratedDeriv k B z)
    have hb := prefixOperator_norm_le (r:=|r|) (abs_nonneg r) (norm_nonneg _)
      dg (extend (iteratedDeriv k B z)) s hi hM (extend_bound _) hsm.aestronglyMeasurable
    rw [prefixOperator,norm_smul,Real.norm_eq_abs,abs_abs] at hb
    simpa [prefixOperator,norm_smul,Real.norm_eq_abs,abs_abs] using hb
  rw [signed_prefix_angular_jet n ht hθ B hB]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(n+1:ℝ))]
  have b₀ := hcap' (n+1) (orderedDg t (tilt R L z))
    (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) hi₀ 2 hM₀
  have b₁ := hcap' n (orderedDg 0 (-(R^2/L)))
    (ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas _ _) hi₁ ((2/L)*ρ^2) hM₁
  refine (add_le_add b₀ (mul_le_mul_of_nonneg_left b₁ (by positivity))).trans_eq ?_
  change _ = 2 * |r| * ‖iteratedDeriv (n+1) B z‖ +
    (n+1:ℝ)*(2/L)*ρ^2 * |r| * ‖iteratedDeriv n B z‖
  ring

#print axioms signed_prefix_angular_frozen_cap
end
end ColdStartV13.V13AngularPrefixJets

