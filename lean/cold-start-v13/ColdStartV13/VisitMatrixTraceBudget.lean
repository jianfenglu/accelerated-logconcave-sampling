import ColdStartV13.VisitMatrixEntropyEndpoints

/-! The exact trace conservation and endpoint budget for the actual matrix OU path. -/
namespace ColdStartV13.VisitMatrixTraceBudget
open MeasureTheory ProbabilityTheory Finset Real Filter Set InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity
open ColdStartV13.VisitSpectralContinuity ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitMatrixEntropyBudget ColdStartV13.VisitMatrixBounds ColdStartV13.VisitMatrixOUDrop
open ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open scoped MeasureTheory ENNReal RealInnerProductSpace Topology ProbabilityTheory
noncomputable section
set_option maxHeartbeats 350000
variable {I E : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))
local notation "Ω" => (E×E)×E

open private measurable_early measurable_priorPoint from ColdStartV13.HeatMarkCoupling
open private clock_pos from ColdStartV13.OUIntegratedMark

def traceCLM : Mat I →L[ℝ] ℝ := ∑ i : I, EuclideanSpace.proj (𝕜 := ℝ) (i,i)

theorem traceCLM_apply (A : Mat I) : traceCLM A = tr (toOperator A) := by
  rw [trace_on_orthonormal (EuclideanSpace.basisFun I ℝ)]
  unfold traceCLM
  rw [_root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [← (EuclideanSpace.basisFun I ℝ).repr_apply_apply,EuclideanSpace.basisFun_repr]
  have h := congrArg (fun D : Mat I => D (i,i)) (toCoordinates_toOperator A)
  exact h.symm

def meanTrace (p : Measure E) (f : E → Mat I) : ℝ := ∫ x, traceCLM (f x) ∂p

theorem heat_trace_conserves (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) (hi : Integrable f p) {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : Ω => traceCLM (heatMark p f (v,early v z))) (coupledLaw p) ∧
      (∫ z : Ω, traceCLM (heatMark p f (v,early v z)) ∂coupledLaw p) = meanTrace p f := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  let A := fun z : Ω => heatMark p f (v,early v z)
  let W := fun z : Ω => f (priorPoint z)
  have hE := measurable_early (E:=E) v
  have hc := condExp_eq_posterior_of_joint μ p measurable_priorPoint hE
    (Real.sqrt_pos.mpr hv) (coupled_early_joint p v) hf hi
  have hAc : Integrable A μ := integrable_condExp.congr hc
  have hEc := ((traceCLM (I:=I)).comp_condExp_comm (m := (inferInstance : MeasurableSpace E).comap (early v))
    ((hi.comp_fst (stdGaussian E)).comp_fst (stdGaussian E)))
  have hEq : μ[fun z => traceCLM (W z) | (inferInstance : MeasurableSpace E).comap (early v)] =ᵐ[μ]
      fun z => traceCLM (A z) :=
    hEc.symm.trans (hc.mono fun _ hz => congrArg (traceCLM (I:=I)) hz)
  refine ⟨(traceCLM (I:=I)).integrable_comp hAc,?_⟩
  change (∫ z, traceCLM (A z) ∂μ) = _
  rw [← integral_congr_ae hEq, integral_condExp hE.comap_le]
  change (∫ z : Ω, traceCLM (f z.1.1) ∂(p.prod (stdGaussian E)).prod (stdGaussian E)) = _
  rw [integral_fun_fst (fun x : E×E => traceCLM (f x.1)),integral_fun_fst (fun x => traceCLM (f x))]
  simp [meanTrace]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem meanTrace_nonneg (p : Measure E) (f : E → Mat I)
    (hPSD : ∀ x, isPSDContraction (f x)) : 0 ≤ meanTrace p f := by
  apply integral_nonneg
  intro z
  change 0 ≤ traceCLM (f z)
  rw [traceCLM_apply,trace_on_orthonormal (EuclideanSpace.basisFun I ℝ)]
  exact sum_nonneg fun i _ => ((hPSD z).2 _).1

theorem heat_entropy_exact_range (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (hd : 0 < dimension I) {v : ℝ} (hv : 0 < v) :
    ridgeLower (dimension I) (meanTrace p f) η ≤ matrixEntropyAtHeat p f η v ∧
      matrixEntropyAtHeat p f η v ≤ ridgeUpper (dimension I) (meanTrace p f) η := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  let A := fun z : Ω => heatMark p f (v,early v z)
  let τ := fun z : Ω => traceCLM (A z)
  let Φ := fun z : Ω => ridgeEntropy η (A z)
  let d := dimension I
  let m := meanTrace p f
  let y := m/d+η
  have hy : 0 < y := add_pos_of_nonneg_of_pos (div_nonneg (meanTrace_nonneg p f hPSD) hd.le) hη
  obtain ⟨H,K,hH,hK⟩ := uniform_ridge_bounds (I:=I) hη C
  have hi : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  obtain ⟨hτ,hτEq⟩ := heat_trace_conserves p f hf hi hv
  change Integrable τ μ at hτ
  change (∫ z, τ z ∂μ) = m at hτEq
  have hPSD' (x : E) := heat_mark_psd_contraction p f hf hB hPSD hv x
  have hF : Continuous (fun x : E => ridgeEntropy η (heatMark p f (v,x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (hPSD' x).1
    have hM : ContinuousAt (fun x : E => heatMark p f (v,x)) x :=
      (heatMark_differentiableAt hi (z := (v,x)) hv).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt
    exact ContinuousAt.comp' (f := fun x : E => heatMark p f (v,x))
      (ridgeEntropy_continuousAt hη _ h.1 (fun x => (h.2 x).1)) hM
  have hΦ : Integrable Φ μ := Integrable.of_bound
    (hF.measurable.comp (measurable_early v)).aestronglyMeasurable H
    (ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs]
      exact hH (A z) (hPSD' (early v z)).1 (hPSD' (early v z)).2))
  have hLow (z : Ω) :
      d*hφ y+(1+log y)*(τ z+(d*η-d*y)) ≤ Φ z := by
    have h := ridge_pointwise_lower hη.le hy (A z) (hPSD' (early v z)).1
    dsimp only [τ,Φ]
    rw [traceCLM_apply]
    exact (le_of_eq (by ring)).trans h
  have hUp (z : Ω) : Φ z ≤ (d-τ z)*hφ η+τ z*hφ (1+η) := by
    dsimp only [τ,Φ]
    rw [traceCLM_apply]
    exact ridge_pointwise_upper hη.le (A z) (hPSD' (early v z)).1
  have hLi : Integrable (fun z => d*hφ y+(1+log y)*(τ z+(d*η-d*y))) μ :=
    (integrable_const _).add ((hτ.add (integrable_const _)).const_mul _)
  have hUi : Integrable (fun z => (d-τ z)*hφ η+τ z*hφ (1+η)) μ :=
    (((integrable_const _).sub hτ).mul_const _).add (hτ.mul_const _)
  have hOut := integral_mono hΦ hUi hUp
  have hIn := integral_mono hLi hΦ hLow
  have hUeq : (∫ z, (d-τ z)*hφ η+τ z*hφ (1+η) ∂μ) = (d-m)*hφ η+m*hφ (1+η) := by
    have hAdd := integral_add (((integrable_const (μ := μ) d).sub hτ).mul_const (hφ η))
      (hτ.mul_const (hφ (1+η)))
    change (∫ z, (d-τ z)*hφ η+τ z*hφ (1+η) ∂μ) =
      (∫ z, (d-τ z)*hφ η ∂μ)+(∫ z, τ z*hφ (1+η) ∂μ) at hAdd
    rw [hAdd,integral_mul_const,integral_mul_const,integral_sub (integrable_const d) hτ,hτEq]
    simp
  have hLeq : (∫ z, d*hφ y+(1+log y)*(τ z+(d*η-d*y)) ∂μ) = d*hφ y := by
    have hAdd := integral_add (integrable_const (μ := μ) (d*hφ y))
      ((hτ.add (integrable_const (d*η-d*y))).const_mul (1+log y))
    change (∫ z, d*hφ y+(1+log y)*(τ z+(d*η-d*y)) ∂μ) =
      (∫ _ : Ω, d*hφ y ∂μ)+(∫ z, (1+log y)*(τ z+(d*η-d*y)) ∂μ) at hAdd
    have hMul : (∫ z, (1+log y)*(τ z+(d*η-d*y)) ∂μ) =
        (1+log y)*(∫ z, τ z+(d*η-d*y) ∂μ) := integral_const_mul _ _
    have hInAdd : (∫ z, τ z+(d*η-d*y) ∂μ) =
        (∫ z, τ z ∂μ)+(∫ _ : Ω, (d*η-d*y) ∂μ) := integral_add hτ (integrable_const _)
    rw [hAdd,hMul,hInAdd,hτEq]
    simp only [integral_const,probReal_univ,one_smul]
    have hdy : d*y = m+d*η := by dsimp [y]; rw [mul_add,mul_div_cancel₀ _ hd.ne']
    rw [hdy]
    ring
  rw [hUeq] at hOut
  rw [hLeq] at hIn
  exact ⟨hIn,hOut⟩

theorem true_matrix_budget_endpoints (p : Measure E) [IsProbabilityMeasure p]
    (f : E → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η) (hd : 0 < dimension I) :
    (∫⁻ t in Ioi (0:ℝ), ∫⁻ z : E×E,
      ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
        (fderiv ℝ (fun x => rootCoordinates η (ouMark p f t x))
         (ColdStartV13.OUGradientBudget.observedPair t z))) ∂(p.prod (stdGaussian E))) ≤
      ENNReal.ofReal (ridgeUpper (dimension I) (meanTrace p f) η-
        ridgeLower (dimension I) (meanTrace p f) η) :=
  true_regularized_matrix_entropy_budget p f hf hB hPSD hη _ _
    (fun _ ht => heat_entropy_exact_range p f hf hB hPSD hη hd (clock_pos ht))

end
end ColdStartV13.VisitMatrixTraceBudget
