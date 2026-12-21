import ColdStartV13.V13RoundingCertificates
import ColdStartV13.RoundingDyadicCap

/-!
# V12.01 gradient-only rounding with a comparison-only public cap
-/

namespace ColdStartV13.V13RoundingDyadic

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.RoundingController ColdStartV13.RoundingMidpoints
open ColdStartV13.ApproxLMCTransfer ColdStartV13.V13RoundingCertificates ColdStartV13.RoundingDyadicCap
open scoped RealInnerProductSpace NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- V12.01: actual finite normalized midpoint controller on the original
gradient oracle returns a nonsingular T with both manuscript geometry
certificates. Each batch location uses one gradient call to U. -/
theorem v13_gradient_rounding_dyadic {U : E → ℝ} (hD : Differentiable ℝ U)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    let d : ℝ := Module.finrank ℝ E
    let r := d/δ
    let n := publicRoundLimit (Module.finrank ℝ E) κ
    let out := search (normalizedOracle d κ (gradient U)) n (Ellipsoid.start 2)
    out.1 ≤ 2*(Module.finrank ℝ E)*n ∧
    ∃ S : Ellipsoid E, out.2 = some S ∧
      ∃ hS : S.det ≠ 0,
        let T := roundedMap S r d κ
        let z := roundedCenter S hS r
        let H := fun x => U (T x)
        LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 ∧
        (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) ∧
        (∀ x, H x ≤ d → ‖x‖ ≤ fallbackR d δ) ∧
        r*‖T‖ ≤ Real.sqrt (2*d*κ) := by
  intro d r n out
  let F := normalizedPotential d κ U
  have hd0 : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  have hr : 0 < r := by unfold r; positivity
  have hF : StrongConvexOn univ 1 F := normalized_curvature hd0 hκ0 hU
  have hFD : Differentiable ℝ F := normalized_differentiable hD _ _
  have hFL : LipschitzWith κ (gradient F) := normalized_smoothness hd0 hD hG
  have hF0 : F 0 = 0 := by simp [F,normalizedPotential,h0]
  have hFn (x : E) : 0 ≤ F x := mul_nonneg (inv_nonneg.mpr hd0.le) (hn _)
  have hFG : gradient F = normalizedOracle d κ (gradient U) := normalized_gradient hD d κ
  obtain ⟨hcost,S,hOut,hS,hK,hI⟩ := dyadic_normalized_rounding hF hFD hF0 hFn hκ hFL hd
  rw [hFG] at hcost hOut
  refine ⟨hcost,S,hOut,hS.ne',?_⟩
  have hOuter := (initial_ball_certificates hF hFD hF0 hFn hκ hFL).2
  simpa only [fallbackR,r] using rounded_output_certificates hκ0 hr S hS.ne' hd h0 hK hI hOuter

end
end ColdStartV13.V13RoundingDyadic
