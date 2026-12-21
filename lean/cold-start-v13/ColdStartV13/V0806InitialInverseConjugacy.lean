import ColdStartV13.V0806InitialAmbientJets
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitStackInitialInverseWeighted
import ColdStartV13.VisitChartDivergence

/-! Identification of the stock inverse-matrix bank with the actual
fixed-observation derivative of the pinned initial chart. The proof uses
the inverse of that very chart to identify the ring inverse. -/
namespace ColdStartV13.V0806InitialInverseConjugacy
open ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.ClockScheduledPathRenderer (initialB)
open ColdStartV13.VisitInitialMarkedReadWeights (identityReads)
open ColdStartV13.VisitFreshLiteralThird (weights_convert)
open ColdStartV13.VisitInverseScoreBanks (score)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "W" => V (Bool×Fin d)

def padded : S≃L[ℝ]W :=
  let F := (twoBlock (ι:=Fin d))
  let I := (projectBlock false).prod (projectBlock true)
  ContinuousLinearEquiv.equivOfInverse' F I
    (by ext1 w
        apply PiLp.ext
        rintro ⟨b,i⟩
        cases b <;> simp [F,I,twoBlock])
    (by apply ContinuousLinearMap.ext; intro z
        exact Prod.ext (twoBlock_fst z) (twoBlock_snd z))

def correction (D : Data d) (t : ℝ) : W→W :=
  includeBlock true ∘ VisitInitialPhysicalMarks.read D.frame t false

theorem physical_mark (D : Data d) (t : ℝ) (x z : X) :
    VisitInitialPhysicalMarks.read D.frame t false (twoBlock (x,z)) =
      initialMomentumAt D.frame D.p1 ((2*t,x),z)-z := by
  simp only [VisitInitialPhysicalMarks.read,twoBlock_fst,twoBlock_snd,
    initialMomentumAt,initialB,identityReads,id_apply,weights_convert D.p D.p1,
    neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem inverse_first (D : Data d) (t : ℝ) (e : S≃S)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let P := correction D t
    let M := score (fderiv ℝ P) 1
    Differentiable ℝ M ∧
    ∀ x w v : X, (includeBlock (ι:=Fin d) true).adjoint
        (M (twoBlock (e.symm (x,w))) (includeBlock true v)) =
      (fderiv ℝ (fun z : X=>(e.symm (x,z)).2) w).adjoint v-v := by
  intro P M
  let B := padded (d:=d)
  let Q := B.symm.toEquiv.trans (e.trans B.toEquiv)
  let I := includeBlock (ι:=Fin d) true
  let O := includeBlock (ι:=Fin d) false
  have hQ : ContDiff ℝ 3 Q := B.contDiff.comp (he.comp B.symm.contDiff)
  have hQi : ContDiff ℝ 3 Q.symm := B.contDiff.comp (hi.comp B.symm.contDiff)
  have hQP : ∀ w,Q w=w+P w := by
    intro w
    let y := B.symm w
    change B (e y)=w+P w
    have hw : B y=w := B.apply_symm_apply w
    rw [←hw,hRead y.1 y.2]
    change O y.1+I (initialMomentumAt D.frame D.p1 ((2*t,y.1),y.2)) =
      O y.1+I y.2+I (VisitInitialPhysicalMarks.read D.frame t false (twoBlock (y.1,y.2)))
    rw [physical_mark,map_sub]
    abel
  have hPd : Differentiable ℝ P := by
    have h : (fun w=>Q w-w)=P := funext fun w=>by rw [hQP]; abel
    rw [←h]
    exact (hQ.differentiable (by norm_num)).sub differentiable_id
  have hM (w : W) : M w=(fderiv ℝ Q.symm (Q w)).adjoint-ContinuousLinearMap.id ℝ W := by
    have hD : fderiv ℝ Q w=ContinuousLinearMap.id ℝ W+fderiv ℝ P w := by
      rw [show (Q:W→W)=(fun w=>w+P w) from funext hQP]
      exact ((hasFDerivAt_id w).add ((hPd w).hasFDerivAt)).fderiv
    obtain ⟨hl,hr⟩ := VisitChartDivergence.pointwise_inverse Q (hQ.differentiable (by norm_num))
      (hQi.differentiable (by norm_num)) w
    let T := ContinuousLinearEquiv.equivOfInverse' (fderiv ℝ Q w) (fderiv ℝ Q.symm (Q w)) hl hr
    have hJ : VisitInverseScoreBanks.J (fderiv ℝ P) w=fderiv ℝ Q.symm (Q w) := by
      unfold VisitInverseScoreBanks.J VisitInverseScoreBanks.A
      rw [←hD]
      change Ring.inverse (↑T.toUnit : W→L[ℝ]W)=_
      rw [Ring.inverse_unit]
      rfl
    change (1:ℝ)⁻¹ • ((VisitInverseScoreBanks.J (fderiv ℝ P) w)-ContinuousLinearMap.id ℝ W).adjoint=_
    rw [hJ,inv_one,one_smul,map_sub,adjoint_id]
  constructor
  · rw [show M=fun w=>(fderiv ℝ Q.symm (Q w)).adjoint-ContinuousLinearMap.id ℝ W from funext hM]
    let T := (adjoint.toContinuousLinearEquiv : (W→L[ℝ]W)≃L[ℝ](W→L[ℝ]W)).toContinuousLinearMap
    exact (T.differentiable.comp (((hQi.fderiv_right (m:=1) (by norm_num)).differentiable_one).comp
      (hQ.differentiable (by norm_num)))).sub_const _
  · intro x w v
    let y := e.symm (x,w)
    let K := fderiv ℝ (fun z : X=>(e.symm (x,z)).2) w
    let A := fderiv ℝ Q.symm (B (x,w))
    have hEy (a : X) : (e.symm (x,a)).1=x := by
      calc
        (e.symm (x,a)).1=(e (e.symm (x,a))).1 :=
          (congrArg Prod.fst (hRead (e.symm (x,a)).1 (e.symm (x,a)).2)).symm
        _=x := congrArg Prod.fst (e.apply_symm_apply (x,a))
    have hF : Q.symm ∘ (fun a : X=>O x+I a)=fun a=>O x+I (e.symm (x,a)).2 := by
      funext a
      change B (e.symm (B.symm (B (x,a))))=B (x,(e.symm (x,a)).2)
      have h := congrArg B (show e.symm (x,a)=(x,(e.symm (x,a)).2) from Prod.ext (hEy a) rfl)
      rw [B.symm_apply_apply]
      exact h
    have hd : Differentiable ℝ (fun z : X=>(e.symm (x,z)).2) :=
      (differentiable_snd.comp ((hi.differentiable (by norm_num)).comp
        ((differentiable_const x).prodMk differentiable_id)))
    have hf : (fderiv ℝ (Q.symm ∘ (fun a : X=>O x+I a)) w)=A.comp I :=
      (((hQi.differentiable (by norm_num) (B (x,w))).hasFDerivAt).comp w
        (I.hasFDerivAt.const_add (O x))).fderiv
    rw [hF] at hf
    have hAI : A.comp I=I.comp K := hf.symm.trans
      (((I.hasFDerivAt.comp w (hd w).hasFDerivAt).const_add (O x)).fderiv)
    have hAdj := congrArg (fun L : X→L[ℝ]W=>L.adjoint) hAI
    rw [adjoint_comp,adjoint_comp] at hAdj
    have hIso : I.adjoint (I v)=v := DFunLike.congr_fun
      ((I.norm_map_iff_adjoint_comp_self).1 (includeBlock_norm true)) v
    have hv : I.adjoint (A.adjoint (I v))=K.adjoint v := by
      have h := DFunLike.congr_fun hAdj (I v)
      change I.adjoint (A.adjoint (I v))=K.adjoint (I.adjoint (I v)) at h
      rwa [hIso] at h
    have hy : Q (twoBlock y)=B (x,w) := by
      change Q (B y)=_
      change B (e (B.symm (B y)))=_
      rw [B.symm_apply_apply,show e y=(x,w) from e.apply_symm_apply _]
    rw [hM,show e.symm (x,w)=y from rfl,hy,sub_apply,id_apply,map_sub,hv,hIso]

#print axioms inverse_first
end
end ColdStartV13.V0806InitialInverseConjugacy

#assert_standard_axioms ColdStartV13.V0806InitialInverseConjugacy.inverse_first
