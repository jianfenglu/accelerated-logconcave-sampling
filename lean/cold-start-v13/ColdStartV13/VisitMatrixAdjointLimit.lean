import ColdStartV13.VisitMatrixPositionCutoff

/-! Noncompact position-adjoint bound with the very same compact-test
constant. The exact matrix cutoff converges in the three source costs
and adjoint energy by DCT. Any dimension factor is in the vanishing
tail domination only, never in the limiting bound. -/
namespace ColdStartV13.VisitMatrixAdjointLimit
open MeasureTheory Filter Set Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixPositionCutoff ColdStartV13.VisitGramGeometry
open scoped ENNReal Topology ContDiff RealInnerProductSpace
noncomputable section
variable {E F : Type*}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 {I : Type*} [Fintype I]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cutField_divergence (e : OrthonormalBasis I ℝ E) (J : E → E)
    (R : E → E →L[ℝ] F) (n : ℕ) (x : E) (hR : DifferentiableAt ℝ R x) :
    localDiv e J (cutField R n) x =
      cutoff n x • localDiv e J R x - ∑ i, (fderiv ℝ (cutoff n) x (e i)) • R x (e i) := by
  unfold localDiv
  rw [Finset.smul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [cutField_fderiv R n x _ hR,add_apply,smul_apply,smul_apply,smul_sub]
  change ⟪J x,e i⟫_ℝ • (cutoff n x • R x (e i)) -
      (cutoff n x • (fderiv ℝ R x (e i)) (e i) +
        fderiv ℝ (cutoff n) x (e i) • R x (e i)) = _
  rw [smul_comm ⟪J x,e i⟫_ℝ (cutoff n x)]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cutField_divergence_dominates (e : OrthonormalBasis I ℝ E) (J : E → E)
    (R : E → E →L[ℝ] F) (n : ℕ) (x : E) (hR : DifferentiableAt ℝ R x)
    {C : ℝ} (hC : ‖fderiv ℝ (cutoff n) x‖ ≤ C) :
    ‖localDiv e J (cutField R n) x‖^2 ≤
      2*‖localDiv e J R x‖^2+2*((Fintype.card I:ℝ)*C)^2*‖R x‖^2 := by
  let D := fderiv ℝ (cutoff n) x
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have hcol (i : I) : ‖D (e i) • R x (e i)‖ ≤ C*‖R x‖ := by
    rw [norm_smul]
    have h₁ : ‖D (e i)‖ ≤ C :=
      (by simpa [e.norm_eq_one] using D.le_opNorm (e i) : ‖D (e i)‖ ≤ ‖D‖).trans hC
    have h₂ : ‖R x (e i)‖ ≤ ‖R x‖ := by
      simpa [e.norm_eq_one] using (R x).le_opNorm (e i)
    exact mul_le_mul h₁ h₂ (norm_nonneg _) hC₀
  have hSum : ‖∑ i, D (e i) • R x (e i)‖ ≤ (Fintype.card I:ℝ)*C*‖R x‖ := by
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hcol i).trans_eq (by
      simp only [sum_const,card_univ,nsmul_eq_mul]; ring))
  have hVD : ‖localDiv e J (cutField R n) x‖ ≤ ‖localDiv e J R x‖ +
      (Fintype.card I:ℝ)*C*‖R x‖ := by
    rw [cutField_divergence e J R n x hR]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hSum)
    rw [norm_smul,Real.norm_of_nonneg (cutoff_range n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range n x).2
  exact (pow_le_pow_left₀ (norm_nonneg _) hVD 2).trans (by
    nlinarith [sq_nonneg (‖localDiv e J R x‖-((Fintype.card I:ℝ)*C)*‖R x‖)])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localDiv_continuous (e : OrthonormalBasis I ℝ E) (J : E → E)
    (R : E → E →L[ℝ] F) (hJ : Continuous J) (hR : ContDiff ℝ 1 R) :
    Continuous (localDiv e J R) := by
  unfold localDiv
  exact continuous_finsetSum _ fun i _ =>
    ((hJ.inner continuous_const).smul ((ContinuousLinearMap.apply ℝ F (e i)).continuous.comp hR.continuous)).sub
      ((ContinuousLinearMap.apply ℝ F (e i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (e i)).continuous.comp
          (hR.continuous_fderiv one_ne_zero)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hsSq_continuous (e : OrthonormalBasis I ℝ E) :
    Continuous (hsSq e : (E →L[ℝ] F) → ℝ) := by
  unfold hsSq
  exact continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.apply ℝ F (e i)).continuous.norm.pow 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem total_cost_continuous (e : OrthonormalBasis I ℝ E) (H : E → E →L[ℝ] E)
    (u : E → E) (R : E → E →L[ℝ] F) (hH : Continuous H) (hu : Continuous u) (hR : ContDiff ℝ 1 R) :
    Continuous (fun x => curvatureCost e H R x+jetCost e R x+scoreCost u R x) := by
  unfold curvatureCost jetCost scoreCost
  refine ((hsSq_continuous e).comp (hR.continuous.clm_comp hH)).add ?_ |>.add
    ((hR.continuous.norm.pow 2).mul (hu.norm.pow 2))
  exact continuous_finsetSum _ fun i _ => (hsSq_continuous e).comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) (e i)).continuous.comp (hR.continuous_fderiv one_ne_zero))

set_option maxHeartbeats 350000 in
theorem matrix_position_adjoint_cutoff_limit (μ : Measure E)
    (e : OrthonormalBasis I ℝ E) (J u : E → E) (H : E → E →L[ℝ] E)
    (hJ : Continuous J) (hu : Continuous u) (hH : Continuous H)
    (R : E → E →L[ℝ] F) (hR : ContDiff ℝ 2 R)
    (hρ : Integrable (fun x => ‖R x‖^2) μ) (hHS : Integrable (fun x => hsSq e (R x)) μ)
    (hD : Integrable (fun x => ‖localDiv e J R x‖^2) μ)
    (hCurv : Integrable (curvatureCost e H R) μ) (hJet : Integrable (jetCost e R) μ)
    (hScore : Integrable (scoreCost u R) μ) (K : ℝ)
    (hCompact : ∀ S : E → E →L[ℝ] F, ContDiff ℝ 2 S → HasCompactSupport S →
      (∫ x, ‖localDiv e J S x‖^2 ∂μ) ≤ K*(∫ x, curvatureCost e H S x+jetCost e S x+scoreCost u S x ∂μ)) :
    (∫ x, ‖localDiv e J R x‖^2 ∂μ) ≤ K*(∫ x, curvatureCost e H R x+jetCost e R x+scoreCost u R x ∂μ) := by
  let S := cutField R
  let A := fun (S : E → E →L[ℝ] F) (x : E) => ‖localDiv e J S x‖^2
  let B := fun (S : E → E →L[ℝ] F) (x : E) => curvatureCost e H S x+jetCost e S x+scoreCost u S x
  obtain ⟨C,_,hC⟩ := cutoff_uniform_gradient (E:=E)
  have hS (n : ℕ) : ContDiff ℝ 2 (S n) := cutField_contDiff R hR n
  have hAs (n : ℕ) : AEStronglyMeasurable (A (S n)) μ :=
    ((localDiv_continuous e J (S n) hJ ((hS n).of_le (by norm_num))).norm.pow 2).aestronglyMeasurable
  have hBs (n : ℕ) : AEStronglyMeasurable (B (S n)) μ :=
    (total_cost_continuous e H u (S n) hH hu ((hS n).of_le (by norm_num))).aestronglyMeasurable
  have hAP (x : E) : ∀ᶠ n in atTop, A (S n) x = A R x := by
    filter_upwards [cutField_eventually R x] with n hn
    simp only [A,localDiv,S,hn.1,hn.2]
  have hBP (x : E) : ∀ᶠ n in atTop, B (S n) x = B R x := by
    filter_upwards [cutField_eventually R x] with n hn
    simp only [B,S,curvatureCost,jetCost,scoreCost,hn.1,hn.2]
  let a := fun x => 2*A R x+2*((Fintype.card I:ℝ)*C)^2*‖R x‖^2
  let b := fun x => curvatureCost e H R x+2*jetCost e R x+
    2*(Fintype.card I:ℝ)*C^2*hsSq e (R x)+scoreCost u R x
  have ha : Integrable a μ := (hD.const_mul 2).add (hρ.const_mul _)
  have hb : Integrable b μ := ((hCurv.add (hJet.const_mul 2)).add (hHS.const_mul _)).add hScore
  have hLA : Tendsto (fun n => ∫ x, A (S n) x ∂μ) atTop (𝓝 (∫ x, A R x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence a hAs ha
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact cutField_divergence_dominates e J R n x (hR.differentiable (by decide) x) (hC n x)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((hAP x).mono fun _ hn => hn.symm)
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
  exact le_of_tendsto_of_tendsto hLA (hLB.const_mul K)
    (Eventually.of_forall fun n => hCompact (S n) (hS n) (cutField_compact R n))

end
end ColdStartV13.VisitMatrixAdjointLimit

open ColdStartV13.VisitMatrixAdjointLimit
#print axioms matrix_position_adjoint_cutoff_limit
