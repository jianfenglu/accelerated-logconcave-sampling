import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGeneralSideFrame
import ColdStartV13.VisitNativeArrayBilinear

/-! Exact contraction onto the observed spare and spatial derivative
indices, before taking absolute values on the original lower law.
The matrix multiplying the momentum score may genuinely depend on X. -/
namespace ColdStartV13.V0808GainSignedMixedTrace
open MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitNativeArrayBilinear (B)
open ColdStartV13.VisitGeneralSideFrame (Frame)
open ColdStartV13.VisitHardSignedPosition (slot)
open ColdStartV13.VisitPositionMixedScore (momScore)
open scoped RealInnerProductSpace
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => X×X

omit [DecidableEq I] [DecidableEq K] in
private theorem dx (g : S→Y) (q : S) (hg : DifferentiableAt ℝ g q) (v : X) :
    fderiv ℝ (fun x=>g (x,q.2)) q.1 v=fderiv ℝ g q (v,0) := by
  have h : HasFDerivAt (fun x : X=>(x,q.2)) (inl ℝ X X) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have he : fderiv ℝ (fun x=>g (x,q.2)) q.1=(fderiv ℝ g q).comp (inl ℝ X X) :=
    (hg.hasFDerivAt.comp q.1 h).fderiv
  exact congrArg (fun M : X→L[ℝ]Y=>M v) he

omit [DecidableEq I] [DecidableEq K] in
private theorem dO (g : S→Y) (q : S) (hg : DifferentiableAt ℝ g q) (v : X) :
    fderiv ℝ (fun o=>g (q.1,o)) q.2 v=fderiv ℝ g q (0,v) := by
  have h : HasFDerivAt (fun o : X=>(q.1,o)) (inr ℝ X X) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have he : fderiv ℝ (fun o=>g (q.1,o)) q.2=(fderiv ℝ g q).comp (inr ℝ X X) :=
    (hg.hasFDerivAt.comp q.2 h).fderiv
  exact congrArg (fun M : X→L[ℝ]Y=>M v) he

omit [DecidableEq I] [DecidableEq K] in
/-- Signed literal sum for the general rectangular, position-dependent
multiplier. The X derivative differentiates N as well as the score. -/
theorem identity (R : Frame I K) (v p : ℝ) (q : S)
    (hG : DifferentiableAt ℝ (fun z=> (R.N z.1).adjoint (momScore (R.lo v p) z)) q)
    (hF : DifferentiableAt ℝ (R.φ p) q) :
    let G := fun z : S=> (R.N z.1).adjoint (momScore (R.lo v p) z)
    (∑ i : I, B G (R.φ p) q (std i,0) (0,std i))=R.pay v p q := by
  intro G
  have hG' : DifferentiableAt ℝ G q := hG
  have hh : VisitHardClosedIdentity.hard (R.lo v) R.N R.φ p q =
      ∑ i : I, ⟪fderiv ℝ G q (0,std i),fderiv ℝ (R.φ p) q (std i,0)⟫_ℝ := by
    unfold VisitHardClosedIdentity.hard
    apply Finset.sum_congr rfl
    intro i _
    change ⟪fderiv ℝ (R.φ p) q (std i,0),fderiv ℝ (fun o=>G (q.1,o)) q.2 (std i)⟫_ℝ=_
    rw [dO G q hG',real_inner_comm]
  have he : VisitActualEasyRead.easy (R.lo v) R.N R.φ p q =
      ∑ i : I, ⟪fderiv ℝ G q (std i,0),fderiv ℝ (R.φ p) q (0,std i)⟫_ℝ := by
    unfold VisitActualEasyRead.easy VisitEasyMixedTerm.pair
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←(std (I:=K)).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro k _
    change (fderiv ℝ (fun x=>G (x,q.2)) q.1 (std i)) k *
      (fderiv ℝ (fun o=>R.φ p (q.1,o)) q.2 (std i)) k=_
    rw [dx G q hG',dO (R.φ p) q hF]
    rw [real_inner_comm (fderiv ℝ (R.φ p) q (0,std i)) (std k)]
    simp only [std,EuclideanSpace.inner_basisFun_real]
  unfold Frame.pay
  rw [hh,he,←Finset.sum_add_distrib]
  rfl

omit [DecidableEq I] [DecidableEq K] in
/-- The correct signed scalar is obtained by equality of the actual
lower conditional integrand, not by a conditional absolute envelope. -/
theorem retained (R : Frame I K) (v p : ℝ)
    (hG : ∀q,DifferentiableAt ℝ (fun z=> (R.N z.1).adjoint (momScore (R.lo v p) z)) q)
    (hF : ∀q,DifferentiableAt ℝ (R.φ p) q) :
    let G := fun z : S=> (R.N z.1).adjoint (momScore (R.lo v p) z)
    (∫ q,∑ i : I,B G (R.φ p) q (std i,0) (0,std i)
      ∂VisitRetainedOUProjection.retainedLower R.μ (VisitGeneralGainClock.time R.gain v p)) =
      R.E v p := by
  intro G
  unfold Frame.E
  exact integral_congr_ae (Filter.Eventually.of_forall fun q=>identity R v p q (hG q) (hF q))

end
end ColdStartV13.V0808GainSignedMixedTrace

#assert_standard_axioms ColdStartV13.V0808GainSignedMixedTrace.identity
#assert_standard_axioms ColdStartV13.V0808GainSignedMixedTrace.retained
#print axioms ColdStartV13.V0808GainSignedMixedTrace.identity
#print axioms ColdStartV13.V0808GainSignedMixedTrace.retained
