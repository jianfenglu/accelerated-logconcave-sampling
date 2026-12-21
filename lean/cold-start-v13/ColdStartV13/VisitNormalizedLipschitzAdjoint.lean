import ColdStartV13.VisitLipschitzPositionAdjoint
namespace ColdStartV13.VisitLipschitzPositionAdjoint
open MeasureTheory Filter Set Finset Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitActualMatrixAdjoint (std tilt tilt_integral)
open ColdStartV13.VisitActualGramWitness (score)
open ColdStartV13.VisitRectangularPositionAdjoint
open ColdStartV13.VisitMatrixPositionCutoff
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped ContDiff Gradient RealInnerProductSpace Topology ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The actual normalized posterior fibre needs only a locally Lipschitz
log tilt; the a.e. score is the original totalized gradient of that tilt. -/
theorem normalized_position_fibre_locallyLipschitz {W ℓ : V I→ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (hℓ : LocallyLipschitz ℓ)
    (hJoint : Integrable (fun x => exp (-(W x-ℓ x))) (volume : Measure (V I)))
    (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (hH : Continuous H)
    (hRoot : ∀ x (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : RField I K) (hR : ContDiff ℝ 2 R) :
    let μ := gibbs (W-ℓ)
    Integrable (fun x => hsSq (std (I:=I)) (R x)) μ →
    Integrable (curvatureCost (std (I:=I)) H R) μ →
    Integrable (jetCost (std (I:=I)) R) μ →
    Integrable (scoreCost (gradient ℓ) R) μ →
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) μ ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂μ) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+
        scoreCost (gradient ℓ) R x ∂μ) := by
  intro μ hS hC hJ hU
  have hI : Integrable (fun x => exp (ℓ x)) (gibbs W) := by
    unfold gibbs
    rw [MeasureTheory.integrable_tilted_iff hZ]
    simp_rw [smul_eq_mul,←Real.exp_add,show ∀ x : V I, -W x+ℓ x=-(W x-ℓ x) by intro x; ring]
    exact hJoint
  let : IsProbabilityMeasure (gibbs W) := MeasureTheory.isProbabilityMeasure_tilted hZ
  let z := ∫ x, exp (ℓ x) ∂gibbs W
  let h := fun x => exp (ℓ x)/z
  have hz : 0 < z := integral_exp_pos hI
  have hh : LocallyLipschitz h :=
    ((contDiff_id.div_const z : ContDiff ℝ 1 (fun u : ℝ => u/z)).locallyLipschitz).comp
      ((Real.contDiff_exp (n:=1)).locallyLipschitz.comp hℓ)
  have hp (x : V I) : 0<h x := div_pos (exp_pos _) hz
  have hScore : score h = gradient ℓ := by
    unfold score gradient
    rw [show (fun x => log (h x)) = fun x => ℓ x-log z by
      funext x
      simp [h,log_div (exp_pos (ℓ x)).ne' hz.ne',log_exp]]
    simp only [fderiv_sub_const]
  have hLaw : tilt W h = μ := tilt_fibre_law W ℓ hZ
  have hT := rectangular_position_adjoint_locallyLipschitz hW hZ hh hp (hI.div_const _) H hH hRoot R hR
  rw [hLaw,hScore] at hT
  exact hT hS hC hJ hU

end
end ColdStartV13.VisitLipschitzPositionAdjoint
