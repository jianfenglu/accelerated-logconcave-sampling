import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.VisitTerminalNativeNSignedMeasurable
import ColdStartV13.VisitTerminalWindowTotalize
namespace ColdStartV13.VisitTerminalNativeJointFrameFields
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_mem)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
variable {I K:Type*}[Fintype I][DecidableEq I]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "S" => X×X
local notation "Q" => X×ℝ

/-- Exact jointly measurable time and signed payoff of the original
N-stratified native frame on its clipped legal window; no measurable
selection of frame witnesses or weaker version of its marked quotient. -/
theorem actual (g:X×(X×K)→ℝ)(mg:Measurable g)(F:X×(X×K)→X)(mF:Measurable F)
    (C:X×K→L[ℝ]X)(s:ℝ→ℝ)(ms:Measurable s)(J:X→ℝ)(mJ:Measurable J)
    {a v:ℝ}(hav:a≤v):
    let W:=fun N:X=>∫u:X×K,g (N,u) ∂((volume:Measure X).prod (volume:Measure K))
    let pN:=fun N u=>g (N,u)/W N
    let T:=fun p=>(chart C (s p)).symm
    let M:=fun N p (z:S)=>∫k:K,pairDensity (pN N) (T p (z,k))
    let φ:=fun N p (z:S)=>(M N p z)⁻¹ • (∫k:K,pairDensity (pN N) (T p (z,k)) • F (N,(T p (z,k)).1))
    let L:=fun N p (z:S)=>log (M N p z)+J z.1+‖z.2‖^2/2+
      log (HeatEquation.prefactor X (1-(s p)^2)/(HeatEquation.prefactor X 1)^2)
    (∀N p,p∈Icc a v→ContDiff ℝ 4 (L N p) ∧ ContDiff ℝ ∞ (φ N p)) →
    ∀(D:X→Frame I I),
      (∀N,(D N).gain=VisitTerminalWindowTotalize.gain s a v) →
      (∀N,(D N).N=(fun _=>ContinuousLinearMap.id ℝ X)) →
      (∀N,(D N).φ=φ N ∘ clip a v) →
      (∀N p,(D N).lo v p=L N (clip a v p)) →
    Measurable (fun z:Q=>time (D z.1).gain v z.2) ∧
    Measurable (fun z:Q×S=>(D z.1.1).pay v z.1.2 z.2) ∧
    Measurable (fun z:Q×S=>posScore ((D z.1.1).lo v z.1.2) z.2) ∧
    Measurable (fun z:Q×S=>(D z.1.1).φ z.1.2 z.2):=by
  intro W pN T M φ L hL D dGain dN dφ dL
  let u:=s ∘ clip a v
  have mu:Measurable u:=ms.comp (show Measurable (clip a v) from by unfold clip;fun_prop)
  obtain ⟨_,mM,_,mφ⟩:=VisitTerminalTaggedWindowJointMeasurable.actual g mg F mF
    (fun _=>C) measurable_const (fun z:Q=>u z.2) (mu.comp measurable_snd)
  let L₀:=fun q:Q=>L q.1 (clip a v q.2)
  let φ₀:=fun q:Q=>φ q.1 (clip a v q.2)
  have mφ₀:Measurable (Function.uncurry φ₀):=mφ
  have mc:Measurable (fun z:Q×S=>
      log (HeatEquation.prefactor X (1-(u z.1.2)^2)/(HeatEquation.prefactor X 1)^2)):=by
    unfold HeatEquation.prefactor
    fun_prop (disch := assumption)
  have mL₀:Measurable (Function.uncurry L₀):=
    (((measurable_log.comp mM).add (mJ.comp (measurable_fst.comp measurable_snd))).add
      (((measurable_snd.comp measurable_snd).norm.pow_const 2).div_const 2)).add mc
  have tEq:(fun z:Q=>time (D z.1).gain v z.2)=
      (fun z:Q=>log (u v)-log (u z.2)):=funext (fun z=>by rw [dGain];rfl)
  have L4(q:Q):ContDiff ℝ 4 (L₀ q):=(hL q.1 _ (clip_mem hav q.2)).1
  have φd(q:Q):Differentiable ℝ (φ₀ q):=(hL q.1 _ (clip_mem hav q.2)).2.differentiable (by simp)
  have qL(q:Q):(D q.1).lo v q.2=L₀ q:=dL q.1 q.2
  have qφ(q:Q):(D q.1).φ q.2=φ₀ q:=congrFun (dφ q.1) q.2
  refine ⟨tEq.symm ▸ measurable_const.sub (measurable_log.comp (mu.comp measurable_snd)),
    VisitTerminalNativeNSignedMeasurable.actual D v L₀ φ₀ mL₀ mφ₀ L4 φd dN qL qφ,?_,?_⟩
  · simp_rw [qL]
    exact (VisitTerminalWindowJetMeasurable.actual L₀ mL₀ L4).2.2.2.2.1
  · simp_rw [qφ]
    exact mφ₀
end
end ColdStartV13.VisitTerminalNativeJointFrameFields
#print axioms ColdStartV13.VisitTerminalNativeJointFrameFields.actual
