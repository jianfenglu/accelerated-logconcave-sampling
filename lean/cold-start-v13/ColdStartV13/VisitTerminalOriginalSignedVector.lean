import ColdStartV13.VisitTerminalSignedNativeNumerator
import ColdStartV13.VisitTerminalNativeImpulseEnvelope
import ColdStartV13.VisitTerminalProjectionStrict
import ColdStartV13.VisitTerminalOriginalPhaseVectors
namespace ColdStartV13.VisitTerminalVectorSignedNumerator
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitStackBoundedJetLinear (linear)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 790000
variable {X E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup E][NormedSpace ℝ E]

private theorem relativeLinear (L:X→L[ℝ]E):Relative L (fun _=>1):=by
  intro n
  obtain ⟨C,hC,hB⟩:=linear L n
  refine ⟨C+‖L‖,by positivity,1,?_⟩
  intro x
  by_cases hn:n=0
  · subst n
    rw [norm_iteratedFDeriv_zero,pow_one,mul_one]
    exact (L.le_opNorm x).trans (mul_le_mul (by linarith) (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) (by positivity))
  · have H:=hB n (by omega) le_rfl x
    rw [pow_one,mul_one]
    exact (H.trans (le_add_of_nonneg_right (norm_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x]))

/-- Vector-valued original Gaussian relative mark. This is the physical
CLM/Riesz read of D log p plus the literal affine Gaussian contribution.
The signed numerator has true same-density derivative ratios of all orders
because p times D log p is exactly Dp. -/
theorem actual (p:X→ℝ)(hp:ContDiff ℝ ∞ p)(hpos:∀x,0<p x)(hR:Relative p p)
    (A:(X→L[ℝ]ℝ)→L[ℝ]E)(L:X→L[ℝ]E):
    let F:=fun x=>A (fderiv ℝ (log ∘ p) x)+L x
    ContDiff ℝ ∞ F ∧ Relative (fun x=>p x • F x) p:=by
  intro F
  let M:=A ∘ fderiv ℝ p
  let N:=fun x=>p x • L x
  have hdp:ContDiff ℝ ∞ (fderiv ℝ p):=hp.fderiv_right (by simp)
  have hlog:ContDiff ℝ ∞ (fderiv ℝ (log ∘ p)):=
    (hp.log fun x=>(hpos x).ne').fderiv_right (by simp)
  have hM:ContDiff ℝ ∞ M:=A.contDiff.comp hdp
  have hN:ContDiff ℝ ∞ N:=hp.smul L.contDiff
  have rM:Relative M p:=by
    intro n
    obtain ⟨D,hD,k,hB⟩:=hR (n+1)
    refine ⟨‖A‖*D,by positivity,k,?_⟩
    intro x
    rw [show M=A ∘ fderiv ℝ p from rfl,A.iteratedFDeriv_comp_left (x:=x) hdp.contDiffAt (by simp)]
    refine (A.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg A)).trans_eq (by ring)
  have rN:Relative N p:=by
    have H:=VisitTerminalSignedNativeNumerator.smul L.contDiff hp (fun _=>by norm_num)
      (fun x=>(hpos x).le) (relativeLinear L) hR
    simpa only [N,one_mul] using H
  have hE:(fun x=>p x • F x)=M+N:=by
    funext x
    have H:ContDiff ℝ 1 p:=hp.of_le (by simp)
    have d:=((H.differentiable_one x).hasFDerivAt.log (hpos x).ne').fderiv
    change p x • (A (fderiv ℝ (log ∘ p) x)+L x)=A (fderiv ℝ p x)+p x • L x
    rw [show fderiv ℝ (log ∘ p) x=fderiv ℝ (fun y=>log (p y)) x from rfl,d,
      map_smul,smul_add,smul_smul,mul_inv_cancel₀ (hpos x).ne',one_smul]
  exact ⟨(A.contDiff.comp hlog).add L.contDiff,hE.symm ▸
    VisitTerminalSignedNativeNumerator.add hM hN (fun x=>(hpos x).le) rM rN⟩
end
end ColdStartV13.VisitTerminalVectorSignedNumerator
#print axioms ColdStartV13.VisitTerminalVectorSignedNumerator.actual
namespace ColdStartV13.VisitTerminalOriginalVectorMark
open Set Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalFrozenSide (pad)
open ColdStartV13.VisitTerminalOriginalMarks (dirB raw source_raw)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitComplementDensity (pairDensity)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 980000

/-- The actual full-vector marked score in the literal positive original
(Y,N,nuisance) chart. Its signed density is a derivative of that same
Haar density plus the old Gaussian linear correction. -/
theorem actual {m d:ℕ}(f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (n:C m)(hn:inner ℝ n n=1)(r:C m){c:ℝ}(hc:0<c):
    let X:=Space d
    let _K:=Space (rank d n)
    let P:=physical n hn
    let E:=(bc m d).trans P
    let g:=fun z=>pairDensity f (E.symm z)*c
    let B₀: X→L[ℝ](B m d) := (0:X→L[ℝ]X).prod (fill r)
    let T:=P.toContinuousLinearMap.comp B₀
    let L:=((row (d:=d) r).comp (ContinuousLinearMap.snd ℝ X (C m→L[ℝ]X))).comp P.symm.toContinuousLinearMap
    let F:=fun x=> (toDual ℝ X).symm ((fderiv ℝ (log ∘ g) x).comp T)+L x
    ContDiff ℝ ∞ g → Relative g g →
      ContDiff ℝ ∞ F ∧ Relative (fun z=>g z • F z) g ∧
      (∀(z:R m d)(q:X),⟪F (E z),q⟫_ℝ=raw f r q z.1) ∧
      ∀z:R m d,F (E z)=VisitTerminalOriginalPhaseVectors.momentum f r z.1:=by
  intro X K P E g B₀ T L F hg hRel
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (VisitComplementDensity.stdDensity_pos _)) hc
  let A:= (toDual ℝ X).symm.toContinuousLinearMap.comp
    ((compL ℝ X ((X×X)×K) ℝ).flip T)
  obtain ⟨hF,hFR⟩:=VisitTerminalVectorSignedNumerator.actual g hg gPos hRel A L
  have test(z:R m d)(q:X):⟪F (E z),q⟫_ℝ=raw f r q z.1:=by
    let Q:=P.symm.toContinuousLinearMap
    have e(x:(X×X)×K):g x=oldDen f (Q x)*c:=rfl
    have logs:(log ∘ g)=(log ∘ oldDen f) ∘ Q+fun _=>log c:=by
      funext x
      change log (g x)=log (oldDen f (Q x))+log c
      rw [e,log_mul ((regular f hf hf₀).2 _).ne' hc.ne']
    have hL₁:ContDiff ℝ 1 (log ∘ oldDen f):=
      ((regular f hf hf₀).1.log (fun y=>((regular f hf hf₀).2 y).ne')).of_le (by norm_num)
    have D:=(((hL₁.differentiable_one (Q (E z))).hasFDerivAt.comp (E z) Q.hasFDerivAt).add_const (log c))
    have DL:fderiv ℝ (log ∘ g) (E z)=(fderiv ℝ (log ∘ oldDen f) (Q (E z))).comp Q:=by
      rw [logs]
      change fderiv ℝ (fun x=>((log ∘ oldDen f) ∘ Q) x+log c) (E z)=_
      exact D.fderiv
    have QTE:Q (E z)=bc m d z:=P.symm_apply_apply _
    have QT:Q (T q)=dirB r q:=P.symm_apply_apply _
    have Lz:L (E z)=(bc m d z).2 r:=by
      change (Q (E z)).2 r=_
      rw [QTE]
    have z₀:(old (pack m d (z,0)))=bc m d z:=rfl
    change inner ℝ ((toDual ℝ X).symm ((fderiv ℝ (log ∘ g) (E z)).comp T)+L (E z)) q=_
    rw [inner_add_left,toDual_symm_apply,ContinuousLinearMap.comp_apply,DL,
      ContinuousLinearMap.comp_apply,QTE,QT,Lz,real_inner_comm q ((bc m d z).2 r),←z₀]
    change source (oldDen f) (pack m d (z,0)) q r=_
    exact source_raw f hf hf₀ (z,0) r q
  refine ⟨hF,hFR,test,?_⟩
  intro z
  apply ext_inner_right ℝ
  intro q
  rw [test,VisitTerminalOriginalPhaseVectors.momentum_test]
end
end ColdStartV13.VisitTerminalOriginalVectorMark
#print axioms ColdStartV13.VisitTerminalOriginalVectorMark.actual
