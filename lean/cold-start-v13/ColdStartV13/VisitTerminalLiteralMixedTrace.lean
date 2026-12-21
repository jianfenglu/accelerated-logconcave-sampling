import ColdStartV13.VisitTerminalNativeWindowFields
namespace ColdStartV13.VisitTerminalLiteralMixedTrace
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitHardSignedPosition (slot)
open scoped RealInnerProductSpace ContDiff Gradient
noncomputable section
set_option maxHeartbeats 1100000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X

def dx (F:S→X)(z:S):X→L[ℝ]X:=fderiv ℝ (fun y=>F (y,z.2)) z.1
def dO (F:S→X)(z:S):X→L[ℝ]X:=fderiv ℝ (fun o=>F (z.1,o)) z.2

private theorem dx_apply (F:S→X)(z:S)(hF:DifferentiableAt ℝ F z)(x:X):
    dx F z x=fderiv ℝ F z (x,0):=by
  have h0:HasFDerivAt (fun y:X=>(y,z.2)) (inl ℝ X X) z.1:=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have h:dx F z=(fderiv ℝ F z).comp (inl ℝ X X):=
    (hF.hasFDerivAt.comp z.1 h0).fderiv
  calc
    _ = ((fderiv ℝ F z).comp (inl ℝ X X)) x := congrArg (fun T:X→L[ℝ]X=>T x) h
    _ = _ := rfl

theorem momSymm (L:S→ℝ)(hL:ContDiff ℝ 2 L)(z:S)(x y:X):
    ⟪dO (momScore L) z x,y⟫_ℝ=⟪dO (momScore L) z y,x⟫_ℝ:=by
  let t:=fun o:X=>L (z.1,o)
  have hT:ContDiff ℝ 2 t:=hL.comp (contDiff_const.prodMk contDiff_id)
  have hW:(fun o:X=>momScore L (z.1,o))=gradient t:=by
    funext o
    exact ColdStartV13.VisitPositionMixedScore.momScore_eq_gradient L (z.1,o)
      (hL.differentiable (by norm_num) _)
  have hF:=((hT.fderiv_right (m:=1) (by norm_num)).differentiable_one z.2).hasFDerivAt
  have hD:=((toDual ℝ X).symm.toContinuousLinearMap.hasFDerivAt.comp z.2 hF).fderiv
  change fderiv ℝ (gradient t) z.2=_ at hD
  rw [dO,hW,hD,comp_apply,comp_apply]
  change ⟪(toDual ℝ X).symm (fderiv ℝ (fderiv ℝ t) z.2 x),y⟫_ℝ =
    ⟪(toDual ℝ X).symm (fderiv ℝ (fderiv ℝ t) z.2 y),x⟫_ℝ
  rw [toDual_symm_apply,toDual_symm_apply]
  exact (hT.contDiffAt (x:=z.2)).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) _ _

theorem mixedSymm (L:S→ℝ)(hL:ContDiff ℝ 2 L)(z:S)(i j:I):
    ⟪dO (posScore L) z (std j),std i⟫_ℝ=⟪dx (momScore L) z (std i),std j⟫_ℝ:=by
  have hW: DifferentiableAt ℝ (momScore L) z:=
    ((ColdStartV13.VisitPositionMixedScore.momScore_smooth L hL).differentiable_one z)
  rw [dx_apply _ _ hW]
  exact (ColdStartV13.VisitPositionMixedScore.mixed_score_transpose L hL z i j).symm

/-- The original scalar continuity calculation summed over the retained
spatial/observed momentum coordinates. No absolute value yet. The momentum
Jacobian's symmetric and mixed-transpose forms are both required. -/
def physical (L:S→ℝ)(f:S→X)(z:S):ℝ:=
  ∑i:I,∑j:I,(
    ⟪dO (momScore L) z (std j),std i⟫_ℝ*⟪dx f z (std i),std j⟫_ℝ +
    ⟪dO (posScore L) z (std j),std i⟫_ℝ*⟪dO f z (std i),std j⟫_ℝ)

theorem identity_pay (d:Frame I I)(hid:d.N=fun _=>ContinuousLinearMap.id ℝ X)
    (v p:ℝ)(hL:ContDiff ℝ 2 (d.lo v p))(hf:Differentiable ℝ (d.φ p))(z:S):
    physical (d.lo v p) (d.φ p) z=d.pay v p z:=by
  let L:=d.lo v p
  let f:=d.φ p
  have H:
      ColdStartV13.VisitHardClosedIdentity.hard (d.lo v) d.N d.φ p z=
        ∑i:I,∑j:I,⟪dO (momScore L) z (std i),std j⟫_ℝ*⟪dx f z (std i),std j⟫_ℝ:=by
    unfold ColdStartV13.VisitHardClosedIdentity.hard
    simp only [hid,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪fderiv ℝ f z (std i,0),dO (momScore L) z (std i)⟫_ℝ=_
    rw [←dx_apply f z (hf z),←(std (I:=I)).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (std j) (dO (momScore L) z (std i)),mul_comm]
  have E:
      ColdStartV13.VisitActualEasyRead.easy (d.lo v) d.N d.φ p z=
        ∑i:I,∑j:I,⟪dx (momScore L) z (std i),std j⟫_ℝ*⟪dO f z (std i),std j⟫_ℝ:=by
    unfold ColdStartV13.VisitActualEasyRead.easy ColdStartV13.VisitEasyMixedTerm.pair
    simp only [hid,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (dx (momScore L) z (std i)) j * (dO f z (std i)) j = _
    simp only [std,EuclideanSpace.inner_basisFun_real]
  unfold Frame.pay
  rw [H,E,physical,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [momSymm (d.lo v p) hL z (std j) (std i),mixedSymm (d.lo v p) hL z i j]

/-- Signed first, absolute last, on the exact #89 retained lower laws.
No numerical bound or derivative transport is added to this identity. -/
theorem sameLower {Θ:Type*}[MeasurableSpace Θ](P:Measure Θ)(rows:Θ→Frame I I)
    (v p:ℝ)(h:∀ᵐθ∂P,(rows θ).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
      ContDiff ℝ 2 ((rows θ).lo v p) ∧ Differentiable ℝ ((rows θ).φ p)):
    |∫θ,∫z,physical ((rows θ).lo v p) ((rows θ).φ p) z ∂ColdStartV13.VisitRetainedOUProjection.retainedLower
        (rows θ).μ (ColdStartV13.VisitGeneralGainClock.time (rows θ).gain v p) ∂P|=
      |∫θ,(rows θ).E v p ∂P|:=by
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with θ hθ
  unfold Frame.E
  exact integral_congr_ae (ae_of_all _ fun z=>identity_pay (rows θ) hθ.1 v p hθ.2.1 hθ.2.2 z)
end
end ColdStartV13.VisitTerminalLiteralMixedTrace
#print axioms ColdStartV13.VisitTerminalLiteralMixedTrace.sameLower
