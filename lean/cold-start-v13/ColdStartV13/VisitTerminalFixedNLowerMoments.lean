import ColdStartV13.VisitTerminalOriginalObservedScoreTests
import ColdStartV13.VisitTerminalLowerCurrentContinuity
namespace ColdStartV13.VisitTerminalFixedNLowerMoments
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalRowLikelihood (var dvar)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitTerminalPaidField (All one prod input)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {X K:Type*} [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K]
 [MeasurableSpace K][BorelSpace K]

/-- All genuine scalar tests of the fixed-N signed pairing are integrable
under the actual positive old nuisance prior. No common moment constant
in the retained side, or fictitious independent lower law, is introduced. -/
theorem actual (g:X×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (RW RD:(X×K)→L[ℝ]X)(N y:X)(J:X→ℝ)(b χ p h:ℝ):
    let μ:=densityLaw (volume:Measure K) (fun k=>g (y,k)/(∫u:K,g (y,u)))
    let R:=fun k:K=>(RW (N,k),RD (N,k))
    let A:=fun q k=>fderiv ℝ (log ∘ g) (y,k) (q,0)
    let U:=fun q k=>A q k+fderiv ℝ J y q
    IsProbabilityMeasure μ ∧ Measurable R ∧
    (∀q,Measurable (U q) ∧ All μ (A q) ∧ All μ (U q) ∧
      Integrable (fun k=>(1+‖R k‖)^2*|U q k|) μ) ∧
    Integrable (fun k=>(1+‖R k‖)^2) μ ∧
    (∀q,All μ (input b h R q)) ∧
    (∀q,All μ (VisitTerminalPaidPhysical.slope (b:=b) (χ:=χ) (p:=p) (h:=h) R q)) ∧
    ∀q o,Measurable (fun k=>⟪vel b χ p h (R k) o,q⟫_ℝ) ∧
      All μ (fun k=>⟪vel b χ p h (R k) o,q⟫_ℝ):=by
  intro μ R A U
  obtain ⟨hp,mom⟩:=VisitTerminalActualNuisanceSlice.actual g ht y
  let _:IsProbabilityMeasure μ:=hp
  let Z:=RW.prod RD
  let G:=b • (RW+h • RD)
  let c:=dvar b χ h/(2*var b χ p h)
  let H:=(b • RD)-c • G
  have cR:Continuous R:=Z.continuous.comp (continuous_const.prodMk continuous_id)
  have allLin (L:(X×K)→L[ℝ]X)(q:X)(r:ℝ):
      All μ (fun k=>⟪L (N,k),q⟫_ℝ+r):=by
    apply mom _ (by fun_prop)
    obtain ⟨D,hD,hBound⟩:=VisitTerminalMixedPhysicalFibre.affine_bound L N q r
    refine ⟨D,hD,1,fun k=>?_⟩
    simpa only [Real.norm_eq_abs,real_inner_comm (L (N,k)) q] using hBound k
  have aR:All μ (fun k=>(1+‖R k‖)^2):=by
    apply mom _ (by fun_prop)
    let D:=‖Z‖*(1+‖N‖)
    refine ⟨(1+D)^2,sq_nonneg _,2,fun k=>?_⟩
    have hn:‖(N,k)‖≤(1+‖N‖)*(1+‖k‖):=by
      rw [Prod.norm_def]
      apply max_le <;> nlinarith only [norm_nonneg N,norm_nonneg k,mul_nonneg (norm_nonneg N) (norm_nonneg k)]
    have hc:‖R k‖≤D*(1+‖k‖):=(Z.le_opNorm (N,k)).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) |>.trans_eq (by dsimp [D];ring)
    rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hc,norm_nonneg k]
  have cA(q:X):Continuous (A q):=(ContinuousLinearMap.apply ℝ ℝ (q,(0:K))).continuous.comp
    (((ht.1.log (fun z=>(hg z).ne')).continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id))
  refine ⟨hp,cR.measurable,?_,one aR,?_,?_,?_⟩
  · intro q
    have aA:All μ (A q):=VisitTerminalActualNuisanceSlice.position g ht y q
    have aU:All μ (U q):=fun k=>(aA k).add (memLp_const _)
    have aAbs:All μ (fun k=>|U q k|):=fun k=>by simpa only [Real.norm_eq_abs] using (aU k).norm
    exact ⟨((cA q).add continuous_const).measurable,aA,aU,one (prod aR aAbs)⟩
  · intro q
    have e(k:K):input b h R q k=⟪G (N,k),q⟫_ℝ+0:=by
      rw [add_zero]
      rfl
    rw [show input b h R q=(fun k=>⟪G (N,k),q⟫_ℝ+0) from funext e]
    exact allLin G q 0
  · intro q
    have e(k:K):VisitTerminalPaidPhysical.slope (b:=b) (χ:=χ) (p:=p) (h:=h) R q k=⟪H (N,k),q⟫_ℝ+0:=by
      change b*⟪RD (N,k),q⟫_ℝ-c*⟪G (N,k),q⟫_ℝ=_
      simp only [H,sub_apply,smul_apply,inner_sub_left,real_inner_smul_left,add_zero]
    rw [show VisitTerminalPaidPhysical.slope (b:=b) (χ:=χ) (p:=p) (h:=h) R q=
      (fun k=>⟪H (N,k),q⟫_ℝ+0) from funext e]
    exact allLin H q 0
  · intro q o
    have e(k:K):⟪vel b χ p h (R k) o,q⟫_ℝ=⟪H (N,k),q⟫_ℝ+c*⟪o,q⟫_ℝ:=by
      change ⟪b • RD (N,k)+c • (o-b • (RW (N,k)+h • RD (N,k))),q⟫_ℝ=_
      simp only [H,G,sub_apply,smul_apply,add_apply,inner_add_left,inner_sub_left,real_inner_smul_left]
      ring
    rw [show (fun k=>⟪vel b χ p h (R k) o,q⟫_ℝ)=(fun k=>⟪H (N,k),q⟫_ℝ+c*⟪o,q⟫_ℝ) from funext e]
    exact ⟨(show Continuous (fun k:K=>⟪H (N,k),q⟫_ℝ+c*⟪o,q⟫_ℝ) from by fun_prop).measurable,
      allLin H q (c*⟪o,q⟫_ℝ)⟩
end
end ColdStartV13.VisitTerminalFixedNLowerMoments
#print axioms ColdStartV13.VisitTerminalFixedNLowerMoments.actual
