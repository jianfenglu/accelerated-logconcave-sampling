import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
import ColdStartV13.VisitTerminalLiteralMixedTrace
namespace ColdStartV13.VisitTerminalNativeNSignedMeasurable
open Set Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitTerminalSpatialParamMeas (fderiv_joint)
open ColdStartV13.VisitTerminalLiteralMixedTrace (physical dx dO identity_pay)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 890000
variable {N I:Type*}[MeasurableSpace N][Fintype I][DecidableEq I]
local notation "X" => ColdStartV13.GaussianSobolev.V I
local notation "S" => X×X
local notation "Q" => N×ℝ

omit [DecidableEq I] in
private theorem slots (f:Q→S→X)(mF:Measurable (Function.uncurry f))(hF:∀q,Differentiable ℝ (f q))(i:X):
    Measurable (fun z:Q×S=>dx (f z.1) z.2 i) ∧
    Measurable (fun z:Q×S=>dO (f z.1) z.2 i):=by
  have mD:=fderiv_joint f mF hF
  let A:=(ContinuousLinearMap.inl ℝ X X)
  let B:=(ContinuousLinearMap.inr ℝ X X)
  constructor
  · have eq(z:Q×S):dx (f z.1) z.2 i=fderiv ℝ (f z.1) z.2 (i,0):=by
      have h:HasFDerivAt (fun y:X=>(y,z.2.2)) A z.2.1:=
        (hasFDerivAt_id z.2.1).prodMk (hasFDerivAt_const z.2.2 z.2.1)
      have hd:HasFDerivAt (fun y=>f z.1 (y,z.2.2))
          ((fderiv ℝ (f z.1) z.2).comp A) z.2.1:=
        (hF z.1 z.2).hasFDerivAt.comp z.2.1 h
      unfold dx
      rw [hd.fderiv]
      rfl
    simp_rw [eq]
    exact (ContinuousLinearMap.apply ℝ X (i,0)).continuous.measurable.comp mD
  · have eq(z:Q×S):dO (f z.1) z.2 i=fderiv ℝ (f z.1) z.2 (0,i):=by
      have h:HasFDerivAt (fun o:X=>(z.2.1,o)) B z.2.2:=
        (hasFDerivAt_const z.2.1 z.2.2).prodMk (hasFDerivAt_id z.2.2)
      have hd:HasFDerivAt (fun o=>f z.1 (z.2.1,o))
          ((fderiv ℝ (f z.1) z.2).comp B) z.2.2:=
        (hF z.1 z.2).hasFDerivAt.comp z.2.2 h
      unfold dO
      rw [hd.fderiv]
      rfl
    simp_rw [eq]
    exact (ContinuousLinearMap.apply ℝ X (0,i)).continuous.measurable.comp mD

/-- Measurability of the *signed* sum on the native N-first compact window.
The extension clips only precision, not N, and no regularity of the
per-side disintegration in the side variable is assumed. -/
theorem actual (D:N→Frame I I)(v:ℝ)(L:Q→S→ℝ)(φ:Q→S→X)
    (mL:Measurable (Function.uncurry L))(mφ:Measurable (Function.uncurry φ))
    (hL:∀q,ContDiff ℝ 4 (L q))(hφ:∀q,Differentiable ℝ (φ q))
    (hN:∀n,(D n).N=(fun _=>ContinuousLinearMap.id ℝ X))
    (eL:∀q,(D q.1).lo v q.2=L q)(eφ:∀q,(D q.1).φ q.2=φ q):
    Measurable (fun z:Q×S=>(D z.1.1).pay v z.1.2 z.2):=by
  let U:=fun q=>posScore (L q)
  let W:=fun q=>momScore (L q)
  have h2(q:Q):ContDiff ℝ 2 (L q):=(hL q).of_le (by norm_num)
  have hU(q:Q):Differentiable ℝ (U q):=(ColdStartV13.VisitPositionMixedScore.posScore_smooth _ (h2 q)).differentiable_one
  have hW(q:Q):Differentiable ℝ (W q):=(ColdStartV13.VisitPositionMixedScore.momScore_smooth _ (h2 q)).differentiable_one
  obtain ⟨mW,_,_,_,mU,_⟩:=VisitTerminalWindowJetMeasurable.actual L mL hL
  have P:Measurable (fun z:Q×S=>physical (L z.1) (φ z.1) z.2):=by
    unfold physical
    exact Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>by
      have K(i₀:X)(G:Q×S→X)(mG:Measurable G):Measurable (fun z=>⟪G z,i₀⟫_ℝ):=by
        have e:(fun z=>⟪G z,i₀⟫_ℝ)=(fun z=>(innerSL ℝ i₀) (G z)):=by
          funext z
          exact real_inner_comm _ _
        rw [e]
        change Measurable ((innerSL ℝ i₀) ∘ G)
        exact (innerSL ℝ i₀).continuous.measurable.comp mG
      exact ((K _ _ (slots W mW hW (std j)).2).mul (K _ _ (slots φ mφ hφ (std i)).1)).add
        ((K _ _ (slots U mU hU (std j)).2).mul (K _ _ (slots φ mφ hφ (std i)).2))
  have Eq:(fun z:Q×S=>physical (L z.1) (φ z.1) z.2)=
      (fun z:Q×S=>(D z.1.1).pay v z.1.2 z.2):=by
    funext z
    have A:ContDiff ℝ 2 ((D z.1.1).lo v z.1.2):=(eL z.1).symm ▸ h2 z.1
    have B:Differentiable ℝ ((D z.1.1).φ z.1.2):=(eφ z.1).symm ▸ hφ z.1
    simpa only [eL,eφ] using identity_pay (D z.1.1) (hN _) v z.1.2 A B z.2
  exact Eq ▸ P
end
end ColdStartV13.VisitTerminalNativeNSignedMeasurable
#print axioms ColdStartV13.VisitTerminalNativeNSignedMeasurable.actual
