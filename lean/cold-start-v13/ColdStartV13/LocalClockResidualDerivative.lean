import ColdStartV13.LocalGQuadrature

/-! Actual local clock residual derivative before the clock-energy
estimate. The mixed derivative follows from the physical finite table. -/
open private ColdStartV13.LocalZeroGainClock.prim_smooth from ColdStartV13.LocalZeroGainClock

namespace ColdStartV13.LocalClockResidualDerivative
open Set Finset
open ColdStartV13.LocalGQuadrature ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.LocalZeroGainBlock ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficients ColdStartV13.LocalZeroGainClock ColdStartV13.QuadratureTail
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

def partialW (C : ℝ→(E×E)→E) (u : ℝ) (z w : E×E) : E :=
  fderiv ℝ (C u) z w

def defectC (C : ℝ→(E×E)→E) (u : ℝ) (z w : E×E) : E :=
  deriv (fun t => C t z) u - partialW C u z w

/-- This derivative is for the actual spatial residual, not an
independently specified time-dependent vector field. The auxiliary
hypotheses express only differentiability of the fitted center and force. -/
theorem physical_residual_derivative (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (x : E) (z w : E×E) (u : ℝ)
    (hQ : ∀ j : Cube p,DifferentiableAt ℝ (fun A : E×E => actualForce F hr hr1 (x,A) j) z)
    (hC : DifferentiableAt ℝ (fun A : E×E => fittedC F hr hr1 u (x,A)) z)
    (htC : DifferentiableAt ℝ (fun t => fittedC F hr hr1 t (x,z)) u)
    (hf : DifferentiableAt ℝ (outForce F r x) (fittedC F hr hr1 u (x,z))) :
    let C := fun t A => fittedC F hr hr1 t (x,A)
    let R := fun t A => localResidual F hr hr1 t (x,A)
    HasDerivAt (fun t => physicalDeltaG F hr hr1 t (x,z) w+R t z)
      (partialW R u z w-(1/2:ℝ) • (fderiv ℝ (outForce F r x) (C u z) (defectC C u z w))) u := by
  intro C R
  let f := outForce F r x
  let qD := fun j : Cube p => fderiv ℝ (fun A : E×E => actualForce F hr hr1 (x,A) j) z w
  have hR (A : E×E) : R u A =
      (1/2:ℝ) • (F.force r x-f (C u A)) -
       (1/2:ℝ) • ∑ j, gRate p u j • actualForce F hr hr1 (x,A) j := by
    unfold R localResidual
    rw [(fittedG_hasDerivAt F hr hr1 u (x,A)).deriv]
  have hRdx := (((hf.hasFDerivAt.comp z hC.hasFDerivAt).const_sub (F.force r x)).const_smul
    (1/2:ℝ)).sub ((HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (hQ j).hasFDerivAt.const_smul
      (gRate p u j))).const_smul (1/2:ℝ))
  have hR' : partialW R u z w =
      -(1/2:ℝ) • (fderiv ℝ f (C u z) (partialW C u z w)) -
        (1/2:ℝ) • ∑ j, gRate p u j • qD j := by
    rw [partialW,funext hR]
    have hh := congrArg (fun D : (E×E)→L[ℝ] E => D w) hRdx.fderiv
    change (fderiv ℝ (fun A : E×E => (1/2:ℝ) • (F.force r x-f (C u A))-
      (1/2:ℝ) • ∑ j, gRate p u j • actualForce F hr hr1 (x,A) j) z) w = _ at hh
    simpa only [sub_apply,smul_apply,_root_.sum_apply,neg_apply,ContinuousLinearMap.comp_apply,
      neg_smul,smul_neg,partialW,qD,f,C] using hh
  have he (t : ℝ) : physicalDeltaG F hr hr1 t (x,z) w+R t z =
      (1/2:ℝ) • (F.force r x-f (C t z))-
      (w.2+(1/2:ℝ) • ∑ j, gRow p t j • qD j) := by
    rw [physicalDeltaG_eq F hr hr1 t (x,z) w hQ]
    unfold R localResidual
    rw [(fittedG_hasDerivAt F hr hr1 t (x,z)).deriv]
    change _+((1/2:ℝ) • (F.force r x-f (C t z))-
      (1/2:ℝ) • ∑ j, gRate p t j • actualForce F hr hr1 (x,z) j) = _
    abel
  rw [funext he,hR',defectC]
  have hT := (((hf.hasFDerivAt.comp_hasDerivAt u htC.hasDerivAt).const_sub
    (F.force r x)).const_smul (1/2:ℝ)).sub
      (((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (gRow_hasDerivAt p j u).smul_const (qD j))).const_smul
        (1/2:ℝ)).const_add w.2)
  apply hT.congr_deriv
  simp only [map_sub,smul_sub,neg_smul,smul_neg,f,C]
  abel

/-- Initial value of the real local residual antiderivative. The warm
off-diagonal momentum velocity can be substituted independently using
the exact weighted-skew source identity. -/
theorem physical_residual_start (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (x : E) (z w : E×E) :
    physicalDeltaG F hr hr1 0 (x,z) w+localResidual F hr hr1 0 (x,z) =
      (1/2:ℝ) • (F.force r x-outForce F r x (fittedC F hr hr1 0 (x,z)))-w.2 := by
  have he : (fun y : E×E => fittedG F hr hr1 0 (x,y)) = fun y => y.2 := by
    funext y
    rw [fittedG,phi0_zero]
  unfold physicalDeltaG localResidual
  rw [he]
  have hSnd : fderiv ℝ (fun y : E×E => y.2) z = ContinuousLinearMap.snd ℝ E E :=
    ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x:=z)).fderiv
  rw [hSnd]
  change _-w.2+((1/2:ℝ) • (F.force r x-outForce F r x (fittedC F hr hr1 0 (x,z)))-_) = _
  abel


theorem fittedC_joint_smooth (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x : E)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 2 (F.force t)) :
    ContDiff ℝ 2 (fun a : ℝ×(E×E) => fittedC F hr hr1 a.1 (x,a.2)) := by
  have hθ (j : Cube p) : ContDiff ℝ 2 (fun t => thetaW p r (1/2) (q^2) L t 1 (1/2) j) := by
    have he : (fun t => thetaW p r (1/2) (q^2) L t 1 (1/2) j) =
        (fun t => - (r*dRow p (q^2) 0 1 (1/2) j)-((1/2)/((q^2)^2/L))*zdRow p (q^2) t j) := by
      funext t
      unfold thetaW
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    apply contDiff_const.sub (contDiff_const.mul _)
    unfold zdRow tensor
    exact ((ColdStartV13.LocalZeroGainClock.prim_smooth _ _).mul contDiff_const).mul contDiff_const
  refine (contDiff_fst.comp contDiff_snd).add (ContDiff.sum fun j _ => ?_)
  exact ((hθ j).comp contDiff_fst).smul ((actualForce_contDiff F hr hr1 hF (by norm_num) j).comp
    (contDiff_const.prodMk contDiff_snd))

theorem physical_residual_integral (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (x : E) (z w : E×E) (u : ℝ)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 2 (F.force t)) 
    (hf : ContDiff ℝ 2 (outForce F r x)) :
    let C := fun t A => fittedC F hr hr1 t (x,A)
    let R := fun t A => localResidual F hr hr1 t (x,A)
    physicalDeltaG F hr hr1 u (x,z) w+R u z =
      ((1/2:ℝ) • (F.force r x-outForce F r x (C 0 z))-w.2)+
      ∫ t in (0:ℝ)..u, partialW R t z w-
        (1/2:ℝ) • (fderiv ℝ (outForce F r x) (C t z) (defectC C t z w)) := by
  intro C R
  let D := fun t => partialW R t z w-
        (1/2:ℝ) • (fderiv ℝ (outForce F r x) (C t z) (defectC C t z w))
  have hC := fittedC_joint_smooth F hr hr1 x hF
  have hQ (j : Cube p) : ContDiff ℝ 2 (fun A : E×E => actualForce F hr hr1 (x,A) j) :=
    (actualForce_contDiff F hr hr1 hF (by norm_num) j).comp
      (contDiff_const.prodMk contDiff_id)
  have ht (t : ℝ) : HasDerivAt (fun t => physicalDeltaG F hr hr1 t (x,z) w+R t z) (D t) t :=
    physical_residual_derivative F hr hr1 x z w t
      (fun j => (hQ j).differentiable (by norm_num) z)
      ((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by norm_num) z)
      ((hC.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num) t) (hf.differentiable (by norm_num) _)
  have hD (t : ℝ) : D t =
      -(1/2:ℝ) • (fderiv ℝ (outForce F r x) (C t z)
        (deriv (fun v => C v z) t)) -
      (1/2:ℝ) • ∑ j, gRate p t j • fderiv ℝ (fun A : E×E => actualForce F hr hr1 (x,A) j) z w := by
    have he := ht t
    -- The proof above differentiates a direct sum, so this coefficient
    -- follows by uniqueness after writing its cancelled expression.
    have hT (v : ℝ) : physicalDeltaG F hr hr1 v (x,z) w+R v z =
        (1/2:ℝ) • (F.force r x-outForce F r x (C v z))-
        (w.2+(1/2:ℝ) • ∑ j, gRow p v j •
          fderiv ℝ (fun A : E×E => actualForce F hr hr1 (x,A) j) z w) := by
      rw [physicalDeltaG_eq F hr hr1 v (x,z) w
        (fun j => (hQ j).differentiable (by norm_num) z)]
      unfold R localResidual
      rw [(fittedG_hasDerivAt F hr hr1 v (x,z)).deriv]
      change _+((1/2:ℝ) • (F.force r x-outForce F r x (C v z))-
        (1/2:ℝ) • ∑ j,gRate p v j • actualForce F hr hr1 (x,z) j) = _
      abel
    have hdC : DifferentiableAt ℝ (fun v => C v z) t :=
      (hC.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
    have hdf := (hf.differentiable (by norm_num) (C t z)).hasFDerivAt
    have hZ := (((hdf.comp_hasDerivAt t hdC.hasDerivAt).const_sub (F.force r x)).const_smul
      (1/2:ℝ)).sub (((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ =>
        (gRow_hasDerivAt p j t).smul_const (fderiv ℝ
          (fun A : E×E => actualForce F hr hr1 (x,A) j) z w))).const_smul (1/2:ℝ)).const_add w.2)
    rw [funext hT] at he
    simpa only [smul_neg,neg_smul] using he.unique hZ
  have hCont : Continuous D := by
    change Continuous (fun t => D t)
    simp_rw [hD]
    have hT : ContDiff ℝ 2 (fun t => C t z) :=
      hC.comp (contDiff_id.prodMk contDiff_const)
    refine (Continuous.const_smul ((hf.continuous_fderiv (by norm_num)).comp
      hT.continuous |>.clm_apply (hT.continuous_deriv (by norm_num))) _).sub
      (Continuous.const_smul (continuous_finsetSum _ fun j _ => ?_) _)
    exact (g_coeff_continuous p j false).smul continuous_const
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t) (hCont.intervalIntegrable 0 u)
  change (∫ t in (0:ℝ)..u, D t) = _ at hI
  rw [physical_residual_start F hr hr1 x z w] at hI
  change _ = _ + ∫ t in (0:ℝ)..u,D t
  rw [hI]
  abel


open ColdStartV13.VisitController ColdStartV13.Quadrature in
/-- Exact finite-clock form of the local residual identity: the regular
time integral of Δ_G equals the actual nodal sum of the integrated
transport term, plus the initial momentum mismatch. -/
theorem physical_quadrature_residual_balance (hp : 1≤p) (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (x : E) (z w : E×E)
    (hF : ∀ t : ℝ,0<t → t≤1 → ContDiff ℝ 2 (F.force t)) (hf : ContDiff ℝ 2 (outForce F r x)) :
    let C := fun t A => fittedC F hr hr1 t (x,A)
    let R := fun t A => localResidual F hr hr1 t (x,A)
    (∫ u in (0:ℝ)..1, physicalDeltaG F hr hr1 u (x,z) w) =
      ((1/2:ℝ) • (F.force r x-outForce F r x (C 0 z))-w.2)+
      ∑ i : Clock p, outputWeight p i • (∫ t in (0:ℝ)..node ((2^p)^2) i,
        partialW R t z w-(1/2:ℝ) • (fderiv ℝ (outForce F r x) (C t z) (defectC C t z w))) := by
  intro C R
  have hQ (j : Cube p) : DifferentiableAt ℝ (fun A : E×E => actualForce F hr hr1 (x,A) j) z :=
    ((actualForce_contDiff F hr hr1 hF (by norm_num) j).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) z
  rw [←physical_quadrature_transfer hp F hr hr1 (x,z) w hQ]
  simp_rw [physical_residual_integral F hr hr1 x z w _ hF hf]
  simp only [smul_add,Finset.sum_add_distrib]
  rw [←Finset.sum_smul,outputWeight_mass hp,one_smul]

end
end ColdStartV13.LocalClockResidualDerivative
