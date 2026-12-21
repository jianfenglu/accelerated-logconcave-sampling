import ColdStartV13.VisitTerminalNativeNSidePush
import ColdStartV13.VisitTerminalFixedNPhysicalRead
namespace ColdStartV13.VisitTerminalOriginalNHigh
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalActualCompactGain
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitTerminalNoisyRow
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open scoped ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 950000

/-- The same physical whole-tree high or low read on the original old tape,
not a joint law on new retained values. The only law introduced is the
actual canonical N disintegration of the original positive density. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h p:ℝ}(hh:0≤h)(hh₁:h≤1/10)(hp:10≤p)(hw:h*(p+2)≤3/2):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let R:=fun z:Z m d×X=>(side n z.1,VisitTerminalMarkedBayes.center (gain p) h (pair e l z.1)+
      sqrt (var (gain p) χ p h) • z.2)
    let N:=fun z:Z m d×X=>((R z).1.2,((R z).1.1,(R z).2))
    let g:=scaledGain χ h p
    let C:=fixedRead n e l hn χ h
    let H:=fun z:(X×K)×X=>(z.1.1,g • C z.1+sqrt (1-g^2) • z.2)
    ∀(P:Measure X)[IsProbabilityMeasure P](ρ:Kernel X (X×K))[IsMarkovKernel ρ],
      τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)=P ⊗ₘ ρ →
      (τ.prod (stdGaussian X)).map N=P ⊗ₘ ((ρ.prod (Kernel.const X (stdGaussian X))).map H):=by
  intro X n hn K A τ χ e l R N g C H P hpP ρ hρ eq
  let _:IsProbabilityMeasure P:=hpP
  let _:IsMarkovKernel ρ:=hρ
  obtain ⟨_,_,_,hln,hen,_,hχ,hχ'⟩:=dirs η i hη
  have hne : inner ℝ n e=0:=(real_inner_comm _ _).trans hen
  have hnl : inner ℝ n l=0:=(real_inner_comm _ _).trans hln
  have hp₀:0<p:=by linarith
  have hG:0<1-g^2:=(lt_of_lt_of_le (by positivity:0<3/(4*(1+p))))
    (scaled_gain_bounds hχ hχ' hh hh₁ hp hw).2.2.1
  have hg₁:g^2<1:=by linarith only [hG]
  have hStd:safeStd g=sqrt (1-g^2):=by simp [safeStd,hg₁]
  have mR:Measurable R:=by dsimp [R,VisitTerminalMarkedBayes.center];fun_prop
  have mH:Measurable H:=by dsimp [H];fun_prop
  refine VisitTerminalNativeNSidePush.actual τ A A.continuous.measurable P ρ eq R mR H mH ?_
  intro z
  have hside:(A z.1).1=side n z.1:=rfl
  refine ⟨hside.symm,?_⟩
  let t:=(bc m d) z.1
  let u:=A z.1
  have ht : (physical n hn).symm u=t:=(physical n hn).symm_apply_apply _
  have E:=VisitTerminalFixedNPhysicalRead.actual n e l hn hne hnl u.1.1 u.1.2 u.2 z.2 hχ hχ' hh hh₁ hp hw
  dsimp only at E
  rw [show ((u.1.1,u.1.2),u.2)=u by rfl, ht, hStd] at E
  have hObs:obs t.2 l e h p χ z.2=(R z).2:=by
    unfold obs
    rw [map_add,map_smul]
    have hβ:0≤gain p:=(VisitTerminalJointFactor.gain_pos hp₀).le
    have hv:sqrt (var (gain p) χ p h)=gain p*sqrt (1/p-χ*h^2):=by
      unfold var
      rw [sqrt_mul (sq_nonneg _),sqrt_sq hβ]
    change _ = gain p • (t.2 e + h • t.2 (e-l)) + sqrt (var (gain p) χ p h) • z.2
    rw [hv,smul_add,smul_smul]
  have eY:u.1.1=(side n z.1).1:=congrArg (fun a:X×X=>a.1) hside
  have eO:g • C (u.1.1,u.2)+sqrt (1-g^2) • z.2=(R z).2:=E.2.2.symm.trans hObs
  change (u.1.1,g • C (u.1.1,u.2)+sqrt (1-g^2) • z.2)=((side n z.1).1,(R z).2)
  exact congrArg₂ Prod.mk eY eO
end
end ColdStartV13.VisitTerminalOriginalNHigh
#print axioms ColdStartV13.VisitTerminalOriginalNHigh.actual
