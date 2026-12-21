import ColdStartV13.VisitMatrixAdjointLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Fatou transfers the compact position adjoint bound without assuming
the noncompact adjoint already has a finite squared integral. -/
namespace ColdStartV13.VisitMatrixAdjointFatou
open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixPositionCutoff ColdStartV13.VisitMatrixAdjointLimit ColdStartV13.VisitGramGeometry
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section
variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 {I : Type*} [Fintype I]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localDiv_compact (e : OrthonormalBasis I ℝ E) (J : E → E)
    (R : E → E →L[ℝ] F) (hR : HasCompactSupport R) :
    HasCompactSupport (fun x => ‖localDiv e J R x‖^2) := by
  have hD : HasCompactSupport (fderiv ℝ R) := hR.fderiv ℝ
  rw [hasCompactSupport_iff_eventuallyEq] at hR hD ⊢
  filter_upwards [hR,hD] with x hx hd
  unfold localDiv
  rw [show R x = 0 from hx,show fderiv ℝ R x = 0 from hd]
  simp

set_option maxHeartbeats 350000 in
theorem matrix_position_adjoint_fatou (μ : Measure E) [IsFiniteMeasure μ]
    (e : OrthonormalBasis I ℝ E) (J u : E → E) (H : E → E →L[ℝ] E)
    (hJ : Continuous J) (hu : Continuous u) (hH : Continuous H)
    (R : E → E →L[ℝ] F) (hR : ContDiff ℝ 2 R)
    (hHS : Integrable (fun x => hsSq e (R x)) μ)
    (hCurv : Integrable (curvatureCost e H R) μ) (hJet : Integrable (jetCost e R) μ)
    (hScore : Integrable (scoreCost u R) μ) (K : ℝ)
    (hCompact : ∀ S : E → E →L[ℝ] F, ContDiff ℝ 2 S → HasCompactSupport S →
      (∫ x, ‖localDiv e J S x‖^2 ∂μ) ≤ K*(∫ x, curvatureCost e H S x+jetCost e S x+scoreCost u S x ∂μ)) :
    Integrable (fun x => ‖localDiv e J R x‖^2) μ ∧
    (∫ x, ‖localDiv e J R x‖^2 ∂μ) ≤ K*(∫ x, curvatureCost e H R x+jetCost e R x+scoreCost u R x ∂μ) := by
  let S := cutField R
  let A := fun (S : E → E →L[ℝ] F) (x : E) => ‖localDiv e J S x‖^2
  let B := fun (S : E → E →L[ℝ] F) (x : E) => curvatureCost e H S x+jetCost e S x+scoreCost u S x
  obtain ⟨C,_,hC⟩ := cutoff_uniform_gradient (E:=E)
  have hS (n : ℕ) : ContDiff ℝ 2 (S n) := cutField_contDiff R hR n
  have hAc (S' : E → E →L[ℝ] F) (hS' : ContDiff ℝ 2 S') : Continuous (A S') :=
    ((localDiv_continuous e J S' hJ (hS'.of_le (by norm_num))).norm.pow 2)
  have hAi (n : ℕ) : Integrable (A (S n)) μ :=
    (hAc (S n) (hS n)).integrable_of_hasCompactSupport
      (localDiv_compact e J (S n) (cutField_compact R n))
  have hBs (n : ℕ) : AEStronglyMeasurable (B (S n)) μ :=
    (total_cost_continuous e H u (S n) hH hu ((hS n).of_le (by norm_num))).aestronglyMeasurable
  have hAP (x : E) : ∀ᶠ n in atTop, A (S n) x = A R x := by
    filter_upwards [cutField_eventually R x] with n hn
    simp only [A,localDiv,S,hn.1,hn.2]
  have hBP (x : E) : ∀ᶠ n in atTop, B (S n) x = B R x := by
    filter_upwards [cutField_eventually R x] with n hn
    simp only [B,S,curvatureCost,jetCost,scoreCost,hn.1,hn.2]
  let b := fun x => curvatureCost e H R x+2*jetCost e R x+
    2*(Fintype.card I:ℝ)*C^2*hsSq e (R x)+scoreCost u R x
  have hb : Integrable b μ := ((hCurv.add (hJet.const_mul 2)).add (hHS.const_mul _)).add hScore
  have hLB : Tendsto (fun n => ∫ x, B (S n) x ∂μ) atTop (𝓝 (∫ x, B R x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence b hBs hb
    · intro n
      exact ae_of_all _ fun x => by
        have hK : 0 ≤ curvatureCost e H (S n) x := hs_nonneg _ _
        have hD₀ : 0 ≤ jetCost e (S n) x := sum_nonneg fun _ _ => hs_nonneg _ _
        have hU : 0 ≤ scoreCost u (S n) x := by unfold scoreCost; positivity
        rw [Real.norm_of_nonneg (add_nonneg (add_nonneg hK hD₀) hU)]
        have hχ := pow_le_pow_left₀ (cutoff_range n x).1 (cutoff_range n x).2 2
        have hC' : curvatureCost e H (S n) x ≤ curvatureCost e H R x := by
          rw [cutField_curvature]
          exact mul_le_of_le_one_left (hs_nonneg _ _) (by simpa using hχ)
        have hJ' := cutField_jet_dominates e R n x (hR.differentiable (by decide) x) (hC n x)
        have hU' : scoreCost u (S n) x ≤ scoreCost u R x := by
          rw [cutField_score]
          exact mul_le_of_le_one_left (by unfold scoreCost; positivity) (by simpa using hχ)
        exact (add_le_add (add_le_add hC' hJ') hU').trans_eq (by unfold b; ring)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((hBP x).mono fun _ hn => hn.symm)
  let Fₙ := fun n x => ENNReal.ofReal (A (S n) x)
  let Bn := fun n => K*(∫ x, B (S n) x ∂μ)
  let B₀ := K*(∫ x, B R x ∂μ)
  have hMA (n : ℕ) : Measurable (Fₙ n) := (hAc (S n) (hS n)).measurable.ennreal_ofReal
  have hConv : Tendsto (fun n => ENNReal.ofReal (Bn n)) atTop (𝓝 (ENNReal.ofReal B₀)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hLB.const_mul K)
  have hBT : 0 ≤ B₀ := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hLB.const_mul K)
      (Eventually.of_forall fun n => (integral_nonneg fun x => sq_nonneg _).trans
        (hCompact (S n) (hS n) (cutField_compact R n)))
  have hFatou : (∫⁻ x, ENNReal.ofReal (A R x) ∂μ) ≤ ENNReal.ofReal B₀ := calc
    _ = ∫⁻ x, liminf (fun n => Fₙ n x) atTop ∂μ := by
      apply lintegral_congr
      intro x
      symm
      apply Tendsto.liminf_eq
      exact tendsto_const_nhds.congr' ((hAP x).mono (fun n hn => congrArg ENNReal.ofReal hn.symm))
    _ ≤ liminf (fun n => ∫⁻ x, Fₙ n x ∂μ) atTop := lintegral_liminf_le hMA
    _ ≤ liminf (fun n => ENNReal.ofReal (Bn n)) atTop := by
      apply liminf_le_liminf
      · exact Eventually.of_forall fun n => by
          rw [show (∫⁻ x, Fₙ n x ∂μ) = ENNReal.ofReal (∫ x, A (S n) x ∂μ) from
            (ofReal_integral_eq_lintegral_ofReal (hAi n) (ae_of_all _ fun _ => sq_nonneg _)).symm]
          exact ENNReal.ofReal_le_ofReal (hCompact (S n) (hS n) (cutField_compact R n))
      case hv => exact ⟨0,Eventually.of_forall fun _ => bot_le⟩
      case hu => exact hConv.isCoboundedUnder_ge
    _ = _ := hConv.liminf_eq
  have hLower : (∫⁻ x, ENNReal.ofReal (A R x) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFatou
  have hF : Integrable (A R) μ := by
    convert integrable_toReal_of_lintegral_ne_top (hAc R hR).measurable.ennreal_ofReal.aemeasurable hLower using 1
    funext x
    exact (ENNReal.toReal_ofReal (sq_nonneg _)).symm
  refine ⟨hF,?_⟩
  have hI := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFatou)
  rw [←ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),ENNReal.toReal_ofReal hBT] at hI
  exact hI

end
end ColdStartV13.VisitMatrixAdjointFatou
open ColdStartV13.VisitMatrixAdjointFatou
#print axioms matrix_position_adjoint_fatou
