import ColdStartV13.MovingOrthogonalRows
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The velocity half of Eq. (linear), on integrable tests. The derivative
of the raw affine readout and the relative-score projection give the
same bracket because the Hessian pairs with a skew operator. -/

open MeasureTheory InnerProductSpace Filter Set Finset
open scoped Topology RealInnerProductSpace
open ColdStartV13.ObservationAdjoint ColdStartV13.ClockWeightedSkew

namespace ColdStartV13.MovingOrthogonalVelocity

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem row_frame_derivative_skew (L : ℝ → X →L[ℝ] Y)
    {t : ℝ} {V : X →L[ℝ] Y} (hL : HasDerivAt L V t)
    (hFrame : ∀ᶠ s in 𝓝 t, (L s).comp (L s).adjoint = ContinuousLinearMap.id ℝ Y) :
    ((L t).comp V.adjoint).adjoint = -((L t).comp V.adjoint) := by
  let adj : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] X) :=
    (ContinuousLinearMap.adjoint : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X)).toContinuousLinearEquiv.toContinuousLinearMap
  have ha : HasDerivAt (fun s => (L s).adjoint) V.adjoint t :=
    adj.hasFDerivAt.comp_hasDerivAt t hL
  have hd := hL.clm_comp ha
  have h0 : HasDerivAt (fun s => (L s).comp (L s).adjoint) 0 t :=
    (hasDerivAt_const t (ContinuousLinearMap.id ℝ Y)).congr_of_eventuallyEq hFrame
  have hs := hd.unique h0
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact eq_neg_of_add_eq_zero_left hs

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem moving_rows_coordinate_skew {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Y) (L : ℝ → X →L[ℝ] Y)
    {t : ℝ} {V : X →L[ℝ] Y} (hL : HasDerivAt L V t)
    (hFrame : ∀ᶠ s in 𝓝 t, (L s).comp (L s).adjoint = ContinuousLinearMap.id ℝ Y)
    (i j : ι) :
    b.toBasis.coord i (((L t).comp V.adjoint) (b j)) =
      -b.toBasis.coord j (((L t).comp V.adjoint) (b i)) := by
  change b.toBasis.repr (((L t).comp V.adjoint) (b j)) i =
    -b.toBasis.repr (((L t).comp V.adjoint) (b i)) j
  simp only [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,
    row_frame_derivative_skew L hL hFrame, neg_apply, inner_neg_left, real_inner_comm]


theorem projection_velocity {ι : Type*} [Fintype ι] [SecondCountableTopology Y]
    (ν : Measure X) [IsFiniteMeasure ν] (b : OrthonormalBasis ι ℝ Y)
    (L V : X →L[ℝ] Y) (r : X → X) (P : Y → Y)
    (hSk : ∀ i j, b.toBasis.coord i ((L.comp V.adjoint) (b j)) =
      -b.toBasis.coord j ((L.comp V.adjoint) (b i)))
    (hP : StronglyMeasurable P) (hr : Integrable (V ∘ r) ν)
    (hCE : ν[V ∘ r | MeasurableSpace.comap L inferInstance] =ᵐ[ν] P ∘ L)
    (φ : Y → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hRaw : Integrable (fun x => fderiv ℝ φ (L x) (V x)) ν)
    (hInt : Integrable (fun x => fderiv ℝ φ (L x) (V (r x))) ν)
    (hRows : ∀ i, Integrable
      (fun x => fderiv ℝ φ (L x) (b i) * ⟪V.adjoint (b i), x - r x⟫_ℝ) ν)
    (hHess : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ φ) (L x)) (L (V.adjoint (b i))) (b i)) ν)
    (hStein : ∀ i, (∫ x, fderiv ℝ φ (L x) (b i) * ⟪V.adjoint (b i), x - r x⟫_ℝ ∂ν) =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ φ (L y) (b i)) x (V.adjoint (b i)) ∂ν) :
    (∫ x, fderiv ℝ φ (L x) (V x) ∂ν) =
      ∫ y, fderiv ℝ φ y (P y) ∂Measure.map L ν := by
  classical
  let A := fun i x => fderiv ℝ φ (L x) (b i) * ⟪V.adjoint (b i), x - r x⟫_ℝ
  let B := fun i x => (fderiv ℝ (fderiv ℝ φ) (L x)) (L (V.adjoint (b i))) (b i)
  have hEq (i : ι) : (∫ x, A i x ∂ν) = ∫ x, B i x ∂ν := by
    unfold A B
    rw [hStein]
    apply integral_congr_ae
    filter_upwards [] with x
    have hF := ((hφ.fderiv_right (m:=1) (by norm_num)).differentiable_one (L x)).hasFDerivAt
    have h := (hF.comp x L.hasFDerivAt).clm_apply (hasFDerivAt_const (b i) x)
    have hh := congrArg
      (fun D : X →L[ℝ] ℝ => D (V.adjoint (b i))) h.fderiv
    simpa only [Function.comp_apply, add_apply, zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_zero, zero_add,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp] using hh
  have hSum (x : X) :
      fderiv ℝ φ (L x) (V x) - fderiv ℝ φ (L x) (V (r x)) = ∑ i, A i x := by
    rw [← map_sub, ← map_sub]
    conv_lhs => rw [← b.sum_repr (V (x - r x)), map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, b.repr_apply_apply]
    unfold A
    rw [ContinuousLinearMap.adjoint_inner_left]
    ring
  have hZero (x : X) : (∑ i, B i x) = 0 := by
    let H := fderiv ℝ (fderiv ℝ φ) (L x)
    have hH := hφ.contDiffAt.isSymmSndFDerivAt (x:=L x) (by norm_num)
    have he (i : ι) : B i x = H (b i) ((L.comp V.adjoint) (b i)) :=
      hH _ _
    simp_rw [he]
    exact skew_hessian_zero b.toBasis (L.comp V.adjoint) hSk H (fun u v => hH u v)
  have hd : ∫ x, ∑ i, A i x ∂ν = 0 := by
    rw [integral_finsetSum (f:=A) _ (fun i _ => hRows i)]
    calc
      (∑ i, ∫ x, A i x ∂ν) = ∑ i, ∫ x, B i x ∂ν :=
        sum_congr rfl (fun i _ => hEq i)
      _ = ∫ x, ∑ i, B i x ∂ν := (integral_finsetSum (f:=B) _ (fun i _ => hHess i)).symm
      _ = 0 := by simp only [hZero, integral_zero]
  have hraw : (∫ x, fderiv ℝ φ (L x) (V x) ∂ν) =
      ∫ x, fderiv ℝ φ (L x) (V (r x)) ∂ν := by
    apply sub_eq_zero.mp
    rw [← integral_sub hRaw hInt]
    simpa only [hSum] using hd
  rw [hraw]
  exact conditional_pair_map ν L.continuous.measurable (fderiv ℝ φ)
    ((hφ.fderiv_right (m:=1) (by norm_num)).continuous.stronglyMeasurable) (V ∘ r)
    hr hInt P hP hCE

omit [CompleteSpace X] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Differentiation of the actual raw readout law against a smooth test.
Together with the tested projection identity this is the continuity
equation with the conditional relative-score velocity. -/
theorem moving_readout_law_derivative [SecondCountableTopology X]
    (ν : Measure X) (L V : ℝ → X →L[ℝ] Y) {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hL : ∀ s ∈ Ioo a b, HasDerivAt L (V s) s)
    (φ : Y → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hInt : Integrable (fun x => φ (L t x)) ν)
    (D : X → ℝ) (hD : Integrable D ν)
    (hBound : ∀ᵐ x ∂ν, ∀ s ∈ Ioo a b, ‖fderiv ℝ φ (L s x) (V s x)‖ ≤ D x) :
    HasDerivAt (fun s => ∫ x, φ (L s x) ∂ν)
      (∫ x, fderiv ℝ φ (L t x) (V t x) ∂ν) t := by
  have hNh : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hcont : Continuous (fun x => fderiv ℝ φ (L t x) (V t x)) :=
    ((hφ.continuous_fderiv (by norm_num)).comp (L t).continuous).clm_apply (V t).continuous
  have hMeas : ∀ s ∈ Ioo a b, AEStronglyMeasurable (fun x => φ (L s x)) ν := by
    intro s _
    exact (hφ.continuous.comp (L s).continuous).aestronglyMeasurable
  have hPoint (x : X) (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun w => φ (L w x)) (fderiv ℝ φ (L s x) (V s x)) s := by
    have hE := (ContinuousLinearMap.apply ℝ Y x).hasFDerivAt.comp_hasDerivAt s (hL s hs)
    exact ((hφ.differentiable one_ne_zero (L s x)).hasFDerivAt).comp_hasDerivAt s hE
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNh
    (Filter.mem_of_superset hNh hMeas) hInt hcont.aestronglyMeasurable hBound hD
    (ae_of_all _ hPoint)).2


end
end ColdStartV13.MovingOrthogonalVelocity
