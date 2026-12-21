import ColdStartV13.LocalZeroGainLag

/-! The joint (centre, fibre) logarithmic Jacobian is literally the
fibre determinant, so the full differential includes centre directions. -/
namespace ColdStartV13.JointLagDet
open MeasureTheory
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open ColdStartV13.LocalZeroGainLag ColdStartV13.ClockLagDifferential
open ColdStartV13.ComparisonTableTree
open scoped ContDiff NNReal
noncomputable section
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem triangular_det (M : (D×E)→L[ℝ](D×E)) (h : ∀ v, (M v).1=v.1) :
    M.det = ((ContinuousLinearMap.snd ℝ D E).comp
      (M.comp (ContinuousLinearMap.inr ℝ D E))).det := by
  classical
  let b := Module.finBasis ℝ D
  let c := Module.finBasis ℝ E
  let B := (ContinuousLinearMap.snd ℝ D E).comp (M.comp (ContinuousLinearMap.inl ℝ D E))
  let A := (ContinuousLinearMap.snd ℝ D E).comp (M.comp (ContinuousLinearMap.inr ℝ D E))
  change LinearMap.det M.toLinearMap = LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix (b.prod c),← LinearMap.det_toMatrix c]
  have hM : LinearMap.toMatrix (b.prod c) (b.prod c) M.toLinearMap =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c B.toLinearMap)
        (LinearMap.toMatrix c c A.toLinearMap) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl,h,
        Matrix.one_apply,Finsupp.single_apply,eq_comm]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl,h]
    · have he : b.prod c (Sum.inl j) = (b j,0) :=
        Prod.ext (b.prod_apply_inl_fst _ _) (b.prod_apply_inl_snd _ _)
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr,he,B]
    · have he : b.prod c (Sum.inr j) = (0,c j) :=
        Prod.ext (b.prod_apply_inr_fst _ _) (b.prod_apply_inr_snd _ _)
      simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr,he,A]
  rw [hM,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]

theorem triangular_derivative_det {B : (D×E)→E} {z : D×E}
    (hB : DifferentiableAt ℝ B z) :
    (fderiv ℝ (fun y => (y.1,B y)) z).det =
      (fderiv ℝ (fun v => B (z.1,v)) z.2).det := by
  let M := fderiv ℝ (fun y => (y.1,B y)) z
  have hM : M = (ContinuousLinearMap.fst ℝ D E).prod (fderiv ℝ B z) :=
    ((ContinuousLinearMap.fst ℝ D E).hasFDerivAt.prodMk hB.hasFDerivAt).fderiv
  change M.det = _
  rw [triangular_det M (by intro v; rw [hM]; rfl)]
  have hi : HasFDerivAt (fun v : E => (z.1,v)) (ContinuousLinearMap.inr ℝ D E) z.2 :=
    (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id z.2)
  change _ = (fderiv ℝ (B ∘ (fun v : E => (z.1,v))) z.2).det
  rw [(hB.hasFDerivAt.comp z.2 hi).fderiv, hM]
  rfl

section Source
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
variable {p : ℕ} {q L r : ℝ}

set_option maxHeartbeats 1300000 in
theorem phi0_joint_exact_lag (F : Frame p q L H) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {k : NNReal}
    (hLip : LipschitzWith k (correction F hr hr1 u)) (hk : k<1)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t))
    (z v : H×(H×H)) (pA : (H×H)→L[ℝ]ℝ) :
    let T := fun y : H×(H×H) => (y.1,phi0 F hr hr1 u y)
    let V := fun y : H×(H×H) => referencePotential y.2
    let w := fderiv ℝ T z v
    let N := fun y => Ring.inverse (fderiv ℝ T y)-1
    let J := fun y : H×(H×H) =>
      Real.log (referenceDensity y.2)-Real.log (referenceDensity (T y).2)-
        Real.log (fderiv ℝ (fun a => phi0 F hr hr1 u (y.1,a)) y.2).det
    let pJ := pA.comp (ContinuousLinearMap.snd ℝ H (H×H))
    fderiv ℝ J z v =
      fderiv ℝ V (T z) w - fderiv ℝ V z w -
        weightedAdjointPair (fderiv ℝ V z) pJ N z w + pA (w.2-v.2) := by
  intro T V w N J pJ
  let C := fun y : H×(H×H) => ((0:H),correction F hr hr1 u y)
  have hC : ContDiff ℝ 2 C := contDiff_const.prodMk
    (correction_contDiff F hr hr1 u hF (by norm_num))
  have hT : (fun y => y-C y) = T := by
    funext y
    exact Prod.ext (sub_zero y.1) rfl
  have hB : ContDiff ℝ 2 T := hT ▸ contDiff_id.sub hC
  have hP : ContDiff ℝ 2 (phi0 F hr hr1 u) :=
    contDiff_snd.sub (correction_contDiff F hr hr1 u hF (by norm_num))
  have hLipC : LipschitzWith k C := by
    simpa [C] using (LipschitzWith.const (0:H)).prodMk hLip
  let G := fderiv ℝ C z
  have hCg := (hC.differentiable (by norm_num) z).hasFDerivAt
  have hG : ‖G‖<1 := (hCg.le_of_lipschitz hLipC).trans_lt
    (show (k:ℝ)<1 by exact_mod_cast hk)
  have hUnit : IsUnit (1-G) := isUnit_one_sub_of_norm_lt_one (x:=G) hG
  have hd : HasFDerivAt T (1-G) z := hT ▸ (hasFDerivAt_id z).sub hCg
  have hI : (fderiv ℝ T z).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit hUnit.unit,hUnit.unit_spec.trans hd.fderiv.symm⟩
  have hDet (y : H×(H×H)) : (fderiv ℝ T y).det =
      (fderiv ℝ (fun a => phi0 F hr hr1 u (y.1,a)) y.2).det :=
    triangular_derivative_det (hP.differentiable (by norm_num) y)
  have hpos : 0<(fderiv ℝ T z).det := by
    rw [hDet]
    exact (fibreDerivative F hr hr1 u hLip hk
      (fun s hs hs' => (hF s hs hs').of_le (by norm_num)) z.1 z.2).2
  have hJB : J = defect T V V := by
    funext y
    simp only [J,defect,logReferenceDensity_eq,hDet,V]
    ring
  have hv (y : H×(H×H)) : DifferentiableAt ℝ V y :=
    ((refPotential_derivative y.2).comp y (ContinuousLinearMap.snd ℝ H (H×H)).hasFDerivAt).differentiableAt
  rw [hJB]
  exact exact_lag_differential hB.contDiffAt hI hpos (hv z) (hv (T z)) pJ v

end Source
end
end ColdStartV13.JointLagDet
