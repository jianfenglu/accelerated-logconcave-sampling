import ColdStartV13.VisitRegularizedKlein

/-! Continuity of the actual matrix logarithm and ridge entropy, without a
measurable choice of a changing eigenbasis. -/
namespace ColdStartV13.VisitRidgeContinuity

open Finset Real InnerProductSpace MeasureTheory ContinuousLinearMap Filter
open ColdStartV13.VisitRootDerivative ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitSpectralContinuity
open scoped RealInnerProductSpace Topology
noncomputable section

variable {E V I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace V] [Fintype I]
local notation "EndOf" E:max => (E →L[ℝ] E)
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))

omit [FiniteDimensional ℝ E] in
theorem bound_form_perturb (B A : EndOf E) {a b : ℝ}
    (hB : ∀ u, b*‖u‖^2 ≤ ⟪u,B u⟫) (hBA : ‖A-B‖ ≤ b-a) :
    ∀ u, a*‖u‖^2 ≤ ⟪u,A u⟫ := by
  intro u
  have hOp := (A-B).le_opNorm u
  have h2 := mul_le_mul_of_nonneg_right hBA (norm_nonneg u)
  have h3 := mul_le_mul_of_nonneg_left (hOp.trans h2) (norm_nonneg u)
  have hI : |⟪u,(A-B) u⟫| ≤ (b-a)*‖u‖^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [pow_two,mul_left_comm,mul_assoc,mul_comm] using h3
  rw [sub_apply,inner_sub_right] at hI
  linarith [(abs_le.mp hI).1,hB u]

theorem spectralLog_family_continuousAt (A : V → EndOf E)
    (hA : ∀ z, (A z).IsSymmetric) (z : V) (hc : ContinuousAt A z)
    {η : ℝ} (hη : 0 < η) (hz : ∀ u, η*‖u‖^2 ≤ ⟪u,A z u⟫) :
    ContinuousAt (fun x => spectralMap log (A x) (hA x)) z := by
  let k := (η/2)⁻¹*√(Module.finrank ℝ E:ℝ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/(k+1) := by positivity
  have hA0 : ‖A z-A z‖ < min (η/2) (ε/(k+1)) := by simpa using
    (lt_min (show 0 < η/2 by positivity) hδ)
  have hSmall := ((hc.sub continuousAt_const).norm).eventually_lt continuousAt_const hA0
  filter_upwards [hSmall] with y hy
  change ‖A y-A z‖ < min (η/2) (ε/(k+1)) at hy
  have hG : ∀ u, η/2*‖u‖^2 ≤ ⟪u,A y u⟫ := by
    apply bound_form_perturb (A z) (A y) hz
    have hh := (lt_min_iff.mp hy).1
    linarith
  have hGz : ∀ u, η/2*‖u‖^2 ≤ ⟪u,A z u⟫ := by
    intro u
    exact (mul_le_mul_of_nonneg_right (by linarith : η/2 ≤ η) (sq_nonneg _)).trans (hz u)
  have hBound :=
    op_spectral_log_gap (A y) (A z) (hA y) (hA z) (half_pos hη) hG hGz
  rw [dist_eq_norm]
  refine hBound.trans_lt ?_
  change k*‖A y-A z‖ < ε
  have hQ := (lt_div_iff₀ (by positivity : 0 < k+1)).mp (lt_min_iff.mp hy).2
  linarith [norm_nonneg (A y-A z)]

theorem trace_continuous : Continuous (tr (E := E)) := by
  let b := stdOrthonormalBasis ℝ E
  have he : tr (E := E) = fun A => ∑ i, ⟪b i,A (b i)⟫ :=
    funext (trace_on_orthonormal b)
  rw [he]
  exact continuous_finsetSum _ (fun i _ =>
    (innerSL ℝ (b i)).continuous.comp (ContinuousLinearMap.apply ℝ E (b i)).continuous)

theorem ridgeTangent_continuousAt {η : ℝ} (hη : 0 < η) (A : Mat I)
    (hSym : (toOperator A).IsSymmetric) (hPSD : ∀ x, 0 ≤ ⟪x,toOperator A x⟫) :
    ContinuousAt (ridgeTangent (I := I) η) A := by
  let U := fun B : Mat I => symmetricPart (addRidge η B)
  have hu : Continuous U := symmetricPart.continuous.comp
      (toOperator.continuous.add continuous_const)
  have hGap : ∀ x, η*‖x‖^2 ≤ ⟪x,U A x⟫ := by
    simpa only [U,symmetricPart_eq (addRidge η A) (ridge_symmetric η A hSym)] using ridge_gap η A hPSD
  have H := spectralLog_family_continuousAt U (fun _ => symmetricPart_symmetric _) A
    hu.continuousAt hη hGap
  have hId : ridgeTangent (I := I) η = fun B => 1+spectralMap log (U B) (symmetricPart_symmetric _) :=
    funext fun B => tangent_add_id (U B) (symmetricPart_symmetric _)
  rw [hId]
  exact continuousAt_const.add H

theorem ridgeEntropy_continuousAt {η : ℝ} (hη : 0 < η) (A : Mat I)
    (hSym : (toOperator A).IsSymmetric) (hPSD : ∀ x, 0 ≤ ⟪x,toOperator A x⟫) :
    ContinuousAt (ridgeEntropy (I := I) η) A := by
  let U := fun B : Mat I => symmetricPart (addRidge η B)
  have hu : Continuous U := symmetricPart.continuous.comp
      (toOperator.continuous.add continuous_const)
  have hGap : ∀ x, η*‖x‖^2 ≤ ⟪x,U A x⟫ := by
    simpa only [U,symmetricPart_eq (addRidge η A) (ridge_symmetric η A hSym)] using ridge_gap η A hPSD
  have H := spectralLog_family_continuousAt U (fun _ => symmetricPart_symmetric _) A
    hu.continuousAt hη hGap
  exact ContinuousAt.comp' (f := fun B : Mat I => U B * spectralMap log (U B) (symmetricPart_symmetric _))
    trace_continuous.continuousAt (hu.continuousAt.mul H)

end
end ColdStartV13.VisitRidgeContinuity
