import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HopfLaxPointwiseHJ
import ColdStartV13.HeatProbabilityFlow

/-!
# Hopf–Lax along the manuscript heat characteristics
The time derivative along each trajectory is the genuine reverse-time
Hopf–Lax derivative. A contractive inverse implies the spatial gradient
bound without differentiating the inverse. This is the pointwise
material-derivative ingredient in Eq. (reverse-heat), not the subsequent
integration-by-parts or entropy estimate.
-/
namespace ColdStartV13.HeatFlowPulledHJ
open Set Filter Topology MeasureTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxPointwiseHJ
open scoped BoundedContinuousFunction NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_comp_contraction_le (Q : E → ℝ) {g : E → E}
    (hg : LipschitzWith 1 g) (y : E) (hQ : DifferentiableAt ℝ Q (g y)) :
    ‖fderiv ℝ (Q ∘ g) y‖ ≤ ‖fderiv ℝ Q (g y)‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  have h := (hQ.hasFDerivAt.isLittleO.def hε)
  have hc : Tendsto g (𝓝 y) (𝓝 (g y)) := hg.continuous.continuousAt
  filter_upwards [hc.eventually h] with z hz
  let D := fderiv ℝ Q (g y)
  have hv := D.le_opNorm (g z-g y)
  have hdist := hg.dist_le_mul z y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at hdist
  have hcalc := norm_le_norm_sub_add (Q (g z)-Q (g y)) (D (g z-g y))
  have h' := hcalc.trans (add_le_add hz hv)
  change ‖Q (g z)-Q (g y)‖ ≤ (‖D‖+ε)*‖z-y‖
  exact (h'.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hdist (by positivity))

section
variable [ProperSpace E]

/-- All times on a characteristic use the same original point. -/
theorem hasDerivAt_along_pullback (f : E →ᵇ ℝ) (T : ℝ → E ≃ E)
    (b : ℝ) {s : ℝ} (hs : s < b) (x : E)
    (hx : DifferentiableAt ℝ (hopfLaxAt f (b-s)) x) :
    HasDerivAt (fun t => hopfLaxAt f (b-t) ((T t).symm (T t x)))
      (‖fderiv ℝ (hopfLaxAt f (b-s)) x‖^2/2) s := by
  have hd := hasDerivAt_hopfLax_eq f (sub_pos.mpr hs) x hx
  have hh := hd.comp s ((hasDerivAt_id s).const_sub b)
  convert hh using 1
  · funext t
    simp
  · ring

omit [ProperSpace E] in
/-- The spatial gradient of the pulled potential is at most the gradient
before contraction. No derivative of T⁻¹ is assumed. -/
theorem pullback_spatial_energy_le (f : E →ᵇ ℝ) (T : E ≃ E)
    (hT : LipschitzWith 1 T.symm) (r : ℝ) (x : E)
    (hx : DifferentiableAt ℝ (hopfLaxAt f r) x) :
    ‖fderiv ℝ (hopfLaxAt f r ∘ T.symm) (T x)‖^2 ≤ ‖fderiv ℝ (hopfLaxAt f r) x‖^2 := by
  have hh := fderiv_comp_contraction_le (hopfLaxAt f r) hT (T x)
    (by simpa only [Equiv.symm_apply_apply] using hx)
  simpa only [Equiv.symm_apply_apply] using pow_le_pow_left₀ (norm_nonneg _) hh 2

/-- For any absolutely continuous initial reference, the exact
characteristic derivative and the Hamiltonian lower bound hold a.e. in
the original coordinate at each interior reverse-heat time. -/
theorem ae_reverse_heat_material_HJ [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q H : Measure E) [H.IsAddHaarMeasure] (hq : q ≪ H)
    (f : E →ᵇ ℝ) (T : ℝ → E ≃ E) {b s : ℝ} (hs : s < b)
    (hT : LipschitzWith 1 (T s).symm) :
    ∀ᵐ x ∂q, ∃ D : ℝ,
      HasDerivAt (fun t => hopfLaxAt f (b-t) ((T t).symm (T t x))) D s ∧
      ‖fderiv ℝ (hopfLaxAt f (b-s) ∘ (T s).symm) (T s x)‖^2 ≤ 2*D := by
  obtain ⟨L,hL⟩ := ColdStartV13.HopfLaxGeometry.hopfLax_spatial_lipschitz f (sub_pos.mpr hs)
  filter_upwards [hq.ae_le (hL.ae_differentiableAt (μ := H))] with x hx
  refine ⟨‖fderiv ℝ (hopfLaxAt f (b-s)) x‖^2/2, hasDerivAt_along_pullback f T b hs x hx,?_⟩
  calc ‖fderiv ℝ (hopfLaxAt f (b-s) ∘ (T s).symm) (T s x)‖^2
      ≤ ‖fderiv ℝ (hopfLaxAt f (b-s)) x‖^2 := pullback_spatial_energy_le f (T s) hT (b-s) x hx
    _ = 2*(‖fderiv ℝ (hopfLaxAt f (b-s)) x‖^2/2) := by ring

end
end
end ColdStartV13.HeatFlowPulledHJ

#assert_standard_axioms ColdStartV13.HeatFlowPulledHJ.ae_reverse_heat_material_HJ
#print axioms ColdStartV13.HeatFlowPulledHJ.ae_reverse_heat_material_HJ
