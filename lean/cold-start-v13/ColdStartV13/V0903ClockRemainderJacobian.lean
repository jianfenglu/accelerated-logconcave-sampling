import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitSpareTranslation
import ColdStartV13.VisitGainNativeSpare

/-! The actual velocity remainder is a retained matrix applied to the
native momentum score. Both translations of the spare and changes of
the tangent's spare component leave this matrix exactly unchanged. -/
namespace ColdStartV13.V0903ClockRemainderJacobian
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_apply)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitSpareTranslation (inverse_atom derivative_invariant directional_atom)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitAmbientGainPDE (full)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitGainNativeSpare (momentum)
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

def port (v:Fin n→ℝ):X→L[ℝ]S:=(0:X→L[ℝ]X).prod (lift v)
def matrix (C:S≃S)(v:Fin n→ℝ)(y:S):X→L[ℝ]A:=
  (ContinuousLinearMap.snd ℝ X A).comp
    ((fderiv ℝ C (C.symm y)-ContinuousLinearMap.id ℝ S).comp (port v))

theorem native (C:S≃S)(k:Joint X→ℝ)(c v:Fin n→ℝ)(y:S):
    (push C (full k c v) y).2-lift v (momentum k c (C.symm y))=
      matrix C v y (momentum k c (C.symm y)):=rfl

theorem continuous_matrix (C:S≃S)(hC:ContDiff ℝ 2 C)(hi:Continuous C.symm)(v:Fin n→ℝ):
    Continuous (matrix C v):=by
  let T:=ContinuousLinearMap.snd ℝ X A
  let P:=port (d:=d) v
  have e:Continuous (fun y=>fderiv ℝ C (C.symm y)-ContinuousLinearMap.id ℝ S):=
    ((hC.continuous_fderiv (by norm_num)).comp hi).sub continuous_const
  exact ((compL ℝ X S A T).continuous).comp
    (((compL ℝ X S S).flip P).continuous.comp e)

/-- A global chart Lipschitz bound is used *only* to justify the old
conditional expectation. The terminal price itself still uses the observed W
coupon, not this unattenuated estimate. -/
theorem square_integrable (μ:Measure S)(C:S≃S)(hC:ContDiff ℝ 2 C)(hi:Continuous C.symm)
    {L:NNReal}(hl:LipschitzWith L C)(v:Fin n→ℝ)(Z:S→X)(cZ:Continuous Z)(iZ:MemLp Z 2 μ):
    MemLp (fun y=>matrix C v y (Z y)) 2 μ:=by
  let Q:=ContinuousLinearMap.snd ℝ X A
  let I:=ContinuousLinearMap.id ℝ S
  let K:=‖Q‖*((L:ℝ)+‖I‖)*‖port (d:=d) v‖
  refine (iZ.norm.const_mul K).mono' (((continuous_matrix C hC hi v).clm_apply cZ).aestronglyMeasurable)
    (ae_of_all _ (fun y=>?_))
  have hd:‖fderiv ℝ C (C.symm y)-I‖≤(L:ℝ)+‖I‖:=
    (norm_sub_le _ _).trans (add_le_add (norm_fderiv_le_of_lipschitz ℝ hl) le_rfl)
  have hQ:‖matrix C v y‖≤K:=by
    change ‖Q.comp ((fderiv ℝ C (C.symm y)-I).comp (port v))‖≤K
    refine (Q.opNorm_comp_le _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left ((fderiv ℝ C (C.symm y)-I).opNorm_comp_le _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (norm_nonneg _)).trans_eq (mul_assoc ..).symm
  exact ((matrix C v y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))

theorem source_spare (C:S≃S)(hC:Differentiable ℝ C)(j:Fin n)
    (ht:∀y w,C (y+atom j w)=C y+atom j w)(v:Fin n→ℝ)(y:S)(w:X):
    matrix C v (y+atom j w)=matrix C v y:=by
  unfold matrix
  rw [inverse_atom C (atom j w) (fun y=>ht y w) y,
    derivative_invariant C hC (atom j w) (fun y=>ht y w)]

theorem tangent_spare (C:S≃S)(hC:Differentiable ℝ C)(j:Fin n)
    (ht:∀y w,C (y+atom j w)=C y+atom j w)(v u:Fin n→ℝ)
    (hu:∀i,i≠j→u i=v i)(y:S):matrix C u y=matrix C v y:=by
  ext1 w
  let a:=(u j-v j) • w
  have e:port u w=port v w+atom j a:=by
    apply Prod.ext
    · simp [port,atom]
    · ext ij
      rcases ij with ⟨i,k⟩
      change u i*w k=v i*w k+VisitSparePhysical.basis j i*((u j-v j)*w k)
      by_cases h:i=j
      · subst i;simp only [VisitSparePhysical.basis,ite_true,eq_self,one_mul];ring
      · rw [hu i h];simp [VisitSparePhysical.basis,h]
  let L:=fderiv ℝ C (C.symm y)-ContinuousLinearMap.id ℝ S
  have h0:L (atom j a)=0:=by
    change fderiv ℝ C (C.symm y) (atom j a)-atom j a=0
    rw [directional_atom C hC j ht,sub_self]
  change (L (port u w)).2=(L (port v w)).2
  rw [e,map_add,h0,add_zero]

end
end ColdStartV13.V0903ClockRemainderJacobian
#assert_standard_axioms ColdStartV13.V0903ClockRemainderJacobian.tangent_spare
