import ColdStartV13.VisitLocallyLipschitzWeight
import ColdStartV13.VisitMatrixAdjointMeasuredCutoff
import ColdStartV13.VisitRectangularPositionAdjoint

/-! Dimension-free position adjoint for a genuine positive locally
Lipschitz tilted density. All score limits use the same spatial
reference; no approximation of the reference potential is needed. -/
namespace ColdStartV13.VisitLipschitzPositionAdjoint
open MeasureTheory Filter Set Finset Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V partialD)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitActualMatrixAdjoint (std tilt tilt_integral)
open ColdStartV13.VisitActualGramWitness (score)
open ColdStartV13.VisitRectangularPositionAdjoint
open ColdStartV13.VisitMatrixPositionCutoff
open ColdStartV13.VisitMatrixAdjointLimit (localDiv_continuous)
open ColdStartV13.VisitMatrixAdjointFatou (localDiv_compact)
open ColdStartV13.VisitMatrixAdjointMeasuredCutoff
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitLocallyLipschitzWeight
open private cont_grad from ColdStartV13.VisitActualMatrixAdjoint
open private rect_cost_integral compact_costs continuous_costs from ColdStartV13.VisitRectangularPositionAdjoint
open scoped ContDiff Gradient RealInnerProductSpace Topology ENNReal
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

omit [DecidableEq I] in
theorem score_measurable (h : V I→ℝ) : Measurable (score h) :=
  (toDual ℝ (V I)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

set_option maxHeartbeats 600000 in
theorem rectangular_compact_locallyLipschitz {W h : V I→ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (hh : LocallyLipschitz h) (hp : ∀ x,0<h x)
    (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (hH : Continuous H)
    (hRoot : ∀ x (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : RField I K) (hR : ContDiff ℝ 2 R) (hRc : HasCompactSupport R) :
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂tilt W h) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+
        scoreCost (score h) R x ∂tilt W h) := by
  let e := std (I:=I)
  let J := gradient W
  let f := fun x => Real.log (h x)
  let μ := gibbs W
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let A := fun x => ‖localDiv e J R x‖^2
  let U := fun x => ‖R x‖^2
  let C := fun x => curvatureCost e H R x+jetCost e R x
  let S := tsupport R
  obtain ⟨B,L,g,hB,hg,hBv,hLip,hConv,hDConv⟩ :=
    smooth_log_approx_on_compact (positive_log_locallyLipschitz _ hh hp) hRc.isCompact
  have hAbs : μ ≪ (volume : Measure (V I)) := tilted_absolutelyContinuous _ _
  have hD : ∀ᵐ x ∂μ, x∈S → Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) :=
    hAbs.ae_le hDConv
  let hn := fun n x => exp (g n x)
  have hhf (x : V I) : h x = exp (f x) := (Real.exp_log (hp x)).symm
  have hPos (n : ℕ) (x : V I) : 0 < hn n x := exp_pos _
  have hSn (n : ℕ) : score (hn n) = gradient (g n) := by
    unfold score
    rw [show (fun y => log (hn n y)) = g n from funext fun x => Real.log_exp _]
  have hSM (n : ℕ) : ContDiff ℝ 2 (hn n) := ((hg n).of_le (by decide)).exp
  have heB (n : ℕ) (x : V I) : hn n x ≤ exp B :=
    exp_le_exp.mpr ((le_abs_self _).trans (hBv n x))
  have hIn (n : ℕ) : Integrable (hn n) μ :=
    Integrable.of_bound (hSM n).continuous.aestronglyMeasurable (exp B)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hPos n x).le]; exact heB n x)
  obtain ⟨hCc,hEc,_⟩ := continuous_costs H R hH hR (fun _ => 0) continuous_const
  obtain ⟨hCs,hEs,_⟩ := compact_costs H R hRc (fun _ => 0)
  have hAc : Continuous A :=
    (localDiv_continuous e J R (cont_grad (hW.of_le (by decide))) (hR.of_le (by decide))).norm.pow 2
  have hAs : HasCompactSupport A := localDiv_compact e J R hRc
  have hUc : Continuous U := hR.continuous.norm.pow 2
  have hUs : HasCompactSupport U := by
    rw [hasCompactSupport_iff_eventuallyEq] at hRc ⊢
    filter_upwards [hRc] with x hx
    simp [U,show R x=0 from hx]
  have hA₀ (x : V I) : 0≤A x := sq_nonneg _
  have hU₀ (x : V I) : 0≤U x := sq_nonneg _
  have hC₀ (x : V I) : 0≤C x := by
    unfold C curvatureCost jetCost hsSq
    positivity
  have hZero (x : V I) (hx : x ∉ S) : A x=0 ∧ U x=0 ∧ C x=0 := by
    have hr : R x=0 := by
      apply Function.notMem_support.mp
      intro hxR
      exact hx (subset_tsupport R hxR)
    have hd : fderiv ℝ R x=0 := fderiv_of_notMem_tsupport ℝ hx
    simp [A,U,C,localDiv,curvatureCost,jetCost,hsSq,hr,hd]
  let Sa := fun n x => hn n x*A x
  let Sb := fun n x => hn n x*(C x+U x*‖gradient (g n) x‖^2)
  have hALim : Tendsto (fun n => ∫ x, Sa n x ∂μ) atTop (𝓝 (∫ x, h x*A x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => exp B*A x)
      (fun n => ((hSM n).continuous.mul hAc).aestronglyMeasurable)
      ((hAc.integrable_of_hasCompactSupport hAs).const_mul _)
    · intro n
      exact ae_of_all _ fun x => by
        change ‖hn n x*A x‖ ≤ exp B*A x
        rw [Real.norm_of_nonneg (mul_nonneg (hPos n x).le (hA₀ x))]
        exact mul_le_mul_of_nonneg_right (heB n x) (hA₀ x)
    · exact ae_of_all _ fun x => by
        by_cases hx : x∈S
        · rw [hhf]
          exact (Real.continuous_exp.continuousAt.tendsto.comp (hConv x hx)).mul tendsto_const_nhds
        · simpa only [Sa,Pi.mul_apply,(hZero x hx).1,mul_zero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hULim : Tendsto (fun n => ∫ x, Sb n x ∂μ) atTop
      (𝓝 (∫ x, h x*(C x+U x*‖score h x‖^2) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => exp B*(C x+U x*(L:ℝ)^2))
    · intro n
      exact ((hSM n).continuous.mul ((hCc.add hEc).add
        (hUc.mul ((cont_grad ((hg n).of_le (by decide))).norm.pow 2)))).aestronglyMeasurable
    · exact (((hCc.integrable_of_hasCompactSupport hCs).add (hEc.integrable_of_hasCompactSupport hEs)).add
        ((hUc.integrable_of_hasCompactSupport hUs).mul_const _)).const_mul _
    · intro n
      exact ae_of_all _ fun x => by
        have hGrad : ‖gradient (g n) x‖≤(L:ℝ) := by
          unfold gradient
          rw [(toDual ℝ (V I)).symm.norm_map]
          exact norm_fderiv_le_of_lipschitz ℝ (hLip n)
        rw [Real.norm_of_nonneg (mul_nonneg (hPos n x).le
          (add_nonneg (hC₀ x) (mul_nonneg (hU₀ x) (sq_nonneg _))))]
        exact mul_le_mul (heB n x) (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGrad 2) (hU₀ x)))
          (add_nonneg (hC₀ x) (mul_nonneg (hU₀ x) (sq_nonneg _))) (exp_nonneg _)
    · filter_upwards [hD] with x hd
      by_cases hx : x∈S
      · have hhT : Tendsto (fun n => hn n x) atTop (𝓝 (h x)) := by
          rw [hhf]
          exact Real.continuous_exp.continuousAt.tendsto.comp (hConv x hx)
        have huT : Tendsto (fun n => gradient (g n) x) atTop (𝓝 (score h x)) :=
          (toDual ℝ (V I)).symm.continuous.continuousAt.tendsto.comp (hd hx)
        exact hhT.mul (huT.norm.pow 2 |>.const_mul _ |>.const_add _)
      · simpa only [Sb,(hZero x hx).2.1,(hZero x hx).2.2,zero_mul,add_zero,mul_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hBound (n : ℕ) : (∫ x, Sa n x ∂μ) ≤ 50*(∫ x, Sb n x ∂μ) := by
    let t : RectTest W K := ⟨R,hn n,hR,hRc,hSM n,hPos n,hIn n⟩
    have h := dimension_free_rectangular_compact hW hZ H hH hRoot t
    rw [rect_cost_integral H t hH,rectEnergy,tilt_integral W _ (hSM n).continuous.measurable
      (fun x => (hPos n x).le),tilt_integral W _ (hSM n).continuous.measurable (fun x => (hPos n x).le)] at h
    change (∫ x, Sa n x ∂μ) ≤ 50*(∫ x, hn n x*(C x+scoreCost (score (hn n)) R x) ∂μ) at h
    simpa only [hSn,scoreCost,U,Sb] using h
  have hB := le_of_tendsto_of_tendsto hALim (hULim.const_mul 50) (Eventually.of_forall hBound)
  rw [tilt_integral W h hh.continuous.measurable (fun x => (hp x).le),
    tilt_integral W h hh.continuous.measurable (fun x => (hp x).le)]
  exact hB

theorem rectangular_position_adjoint_locallyLipschitz {W h : V I→ℝ} (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (hh : LocallyLipschitz h) (hp : ∀ x,0<h x) (hi : Integrable h (gibbs W))
    (H : ColdStartV13.VisitActualMatrixAdjoint.Field I) (hH : Continuous H)
    (hRoot : ∀ x (i j : I), ⟪(H x).adjoint (std i),(H x).adjoint (std j)⟫_ℝ =
      partialD i (partialD j W) x)
    (R : RField I K) (hR : ContDiff ℝ 2 R)
    (hS : Integrable (fun x => hsSq (std (I:=I)) (R x)) (tilt W h))
    (hC : Integrable (curvatureCost (std (I:=I)) H R) (tilt W h))
    (hJ : Integrable (jetCost (std (I:=I)) R) (tilt W h))
    (hU : Integrable (scoreCost (score h) R) (tilt W h)) :
    Integrable (fun x => ‖localDiv (std (I:=I)) (gradient W) R x‖^2) (tilt W h) ∧
    (∫ x, ‖localDiv (std (I:=I)) (gradient W) R x‖^2 ∂tilt W h) ≤
      50*(∫ x, curvatureCost (std (I:=I)) H R x+jetCost (std (I:=I)) R x+
        scoreCost (score h) R x ∂tilt W h) := by
  let : IsFiniteMeasure (tilt W h) := isFiniteMeasure_withDensity_ofReal hi.2
  exact matrix_position_adjoint_measurable_fatou (tilt W h) (std (I:=I)) (gradient W) (score h) H
    (cont_grad (hW.of_le (by decide))) (score_measurable h) hH R hR hS hC hJ hU 50
    (rectangular_compact_locallyLipschitz hW hZ hh hp H hH hRoot)

end
end ColdStartV13.VisitLipschitzPositionAdjoint
