import ColdStartV13.VisitTerminalActualCompactGain
namespace ColdStartV13.VisitTerminalFixedNPhysicalRead
open Real ContinuousLinearMap
open ColdStartV13.VisitTerminalFrozenSide ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNoisyRow
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitTerminalActualCompactGain
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 750000
def insertZero (m d:ℕ)(n:C m): (Space d×Space (VisitTerminalImpulseFiber.rank d n))→L[ℝ]((Space d×Space d)×Space (VisitTerminalImpulseFiber.rank d n)):=
  ((ContinuousLinearMap.fst ℝ _ _).prod 0).prod (ContinuousLinearMap.snd ℝ _ _)

def fixedRead {m d:ℕ}(n e l:C m)(hn:inner ℝ n n=1)(χ h:ℝ):
    (Space d×Space (VisitTerminalImpulseFiber.rank d n))→L[ℝ]Space d:=
  VisitTerminalImpulseFiber.row ((√(1+χ*h^2))⁻¹ • (e+h • (e-l))) |>.comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((physical n hn).symm.toContinuousLinearMap.comp (insertZero m d n)))

/-- Fixed-N original direction is literally the scaled OU observation of a
single linear read of the unattenuated old bank, retaining Y unchanged. -/
theorem actual {m d:ℕ}(n e l:C m)(hn:inner ℝ n n=1)(hne:inner ℝ n e=0)(hnl:inner ℝ n l=0)
    (Y N:Space d)(K:Space (VisitTerminalImpulseFiber.rank d n))(G:Space d){χ h p:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)
    (hh:0≤h)(hh':h≤1/10)(hp:10≤p)(hP:h*(p+2)≤3/2):
    let z:=(physical n hn).symm ((Y,N),K)
    z.1=Y ∧ z.2 n=N ∧
    obs z.2 l e h p χ G=scaledGain χ h p • fixedRead n e l hn χ h (Y,K)+safeStd (scaledGain χ h p) • G:=by
  intro z
  have hYN:(Y,N)=(z.1,z.2 n):=by
    have hm:=(VisitTerminalImpulseFiber.fixed n hn z Y).1
    change ((physical n hn) ((physical n hn).symm ((Y,N),K))).1=_ at hm
    rw [(physical n hn).apply_symm_apply] at hm
    exact hm
  refine ⟨(congrArg Prod.fst hYN).symm,(congrArg Prod.snd hYN).symm,?_⟩
  let u:=e+h • (e-l)
  let a:=√(1+χ*h^2)
  let t:=a⁻¹ • u
  have ha:0<a:=sqrt_pos.mpr (by positivity)
  have hn₀:inner ℝ n t=0:=by
    dsimp only [t,u]
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,inner_sub_right,hne,hnl]
    ring
  let B:=((kerCoord (VisitTerminalImpulseFiber.row (d:=d) n)).symm K:(C m→L[ℝ]Space d))
  have eC:fixedRead n e l hn χ h (Y,K)=z.2 t:=by
    change ((VisitTerminalImpulseFiber.fill (d:=d) n 0+B:C m→L[ℝ]Space d) t)=
      ((VisitTerminalImpulseFiber.fill (d:=d) n N+B:C m→L[ℝ]Space d) t)
    rw [map_zero,zero_add,add_apply]
    change B t=inner ℝ n t • N+B t
    rw [hn₀,zero_smul,zero_add]
  have aC:scaledGain χ h p • fixedRead n e l hn χ h (Y,K)=gain p • z.2 u:=by
    rw [eC]
    change (a*gain p) • z.2 (a⁻¹ • u)=_
    rw [map_smul,smul_smul,show (a*gain p)*a⁻¹=gain p by field_simp [ha.ne']]
  rw [aC,VisitTerminalActualCompactGain.physical_noise hχ hχ' hh hh' hp hP]
  unfold obs
  rw [smul_add,smul_smul]
end
end ColdStartV13.VisitTerminalFixedNPhysicalRead
#print axioms ColdStartV13.VisitTerminalFixedNPhysicalRead.actual
