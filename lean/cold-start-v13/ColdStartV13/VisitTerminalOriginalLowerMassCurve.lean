import ColdStartV13.VisitTerminalMassReadNativeFibre
import ColdStartV13.VisitTerminalOriginalObservedScoreTests
namespace ColdStartV13.VisitTerminalOriginalLowerMassCurve
open Set Filter Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalOriginalMarks (pos)
open ColdStartV13.VisitTerminalOriginalSideOrder (order)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
open ColdStartV13.VisitPostChartFourthTransport (absScore)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000

/-- The original native h mass-normal curve, with its actual old
position mark, equals the canonical lower Haar curve on one conull
original side set. This is equality for every h on that set, before
taking the derivative, with the original physical row. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (f:State d (m+1)→ℝ)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128){c:ℝ}(hc:0<c)
    {p:ℝ}(hp:10≤p)(J:Space d→ℝ)(hJ:ContDiff ℝ 2 J):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let g:=fun z=>pairDensity f (A.symm z)*c
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let b:=gain p
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) n
    let κ:=condDistrib id S τ
    let W:=VisitTerminalFixedNReadDirection.read (d:=d) n e hn
    let D:=VisitTerminalFixedNReadDirection.read (d:=d) n (e-l) hn
    let r:=fun (n':X)(k:K)=>(W (n',k),D (n',k))
    let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
    let massN:=fun N:X=>∫z:X×K,g₀ (N,z) ∂((volume:Measure X).prod (volume:Measure K))
    let gN:=fun N z=>g₀ (N,z)/massN N
    let prior:=fun N y=>densityLaw (volume:Measure K) (fun k=>gN N (y,k)/(∫u:K,gN N (y,u)))
    let U:=fun q (z:Z m d)=>pos f q (fun y=>fderiv ℝ J y q) z.1
    let V:=fun q (yn:X×X) k=>fderiv ℝ (log ∘ gN yn.2) (yn.1,k) (q,0)+fderiv ℝ J yn.1 q
    τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
    ContDiff ℝ ω g → TameRatio g 1 → Relative g g →
    ∀q:X,∀ᵐ yn∂τ.map S,∀o:X,
      (fun h:ℝ=>mass (κ yn) R (U q) b χ p h o*(inner ℝ q o+normal (κ yn) R b χ p h q o))=
      (fun h:ℝ=>mass (prior yn.2 yn.1) (r yn.2) (V q yn) b χ p h o*
        (inner ℝ q o+normal (prior yn.2 yn.1) (r yn.2) b χ p h q o)):=by
  intro X n hn K A g τ χ b e l R S κ W D r g₀ massN gN prior U V hLaw hg ht hRel q
  let A₀:=A.toHomeomorph.toMeasurableEquiv
  have gPos(z:(X×X)×K):0<g z:=mul_pos (mul_pos (hf₀ _) (stdDensity_pos _)) hc
  obtain ⟨_,hω,ht₀,hR₀,_,_⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hLaw hg ht gPos hRel g
    (hg.of_le (by simp)) hRel
  have Z₀(N:X):0<massN N:=(VisitTerminalPhysicalSideSlice.actual g₀ hω ht₀ g₀ (hω.of_le (by simp)) hR₀ N).1
  have mU:Measurable (U q):=by
    have fC:Continuous (absScore f):=(hf.log (fun x=>(hf₀ x).ne')).continuous_fderiv (by norm_num)
    have jC:Continuous (fderiv ℝ J):=hJ.continuous_fderiv (by norm_num)
    dsimp [U,pos]
    fun_prop
  have H:=VisitTerminalMassReadNativeFibre.actual τ A₀ g ht hLaw R R.continuous.measurable (U q) mU
  have eS:(Prod.fst ∘ (A₀:Z m d→(X×X)×K))=(S:Z m d→X×X):=rfl
  rw [eS] at H
  have hw:(0:ℝ)*(p+2)≤3/2:=by norm_num
  have hDir:=VisitTerminalFixedNReadDirection.actual (d:=d) η i hη (h:=0) le_rfl (by norm_num) hp hw
  have eX(z:Z m d):(A z).1.1=z.1.1:=rfl
  filter_upwards [H] with yn hYn
  intro o
  have hEq:=hYn b χ p q o
  have eR:(fun k=>R (A₀.symm (yn,k)))=r yn.2:=funext (fun k=>(hDir.2.2 yn.1 yn.2 k).1)
  have eM:prior yn.2 yn.1=densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u))):=
    (VisitTerminalNNormalizationCancellation.actual g (hg.of_le (by simp)) gPos yn.2 yn.1 q (Z₀ yn.2) (0:K)).1
  have eU:(fun k=>U q (A₀.symm (yn,k)))=V q yn:=by
    funext k
    have U₀:fderiv ℝ (log ∘ gN yn.2) (yn.1,k) (q,0)=fderiv ℝ (log ∘ g) (yn,k) ((q,0),0):=
      (VisitTerminalNNormalizationCancellation.actual g (hg.of_le (by simp)) gPos yn.2 yn.1 q (Z₀ yn.2) k).2
    have Aeq:A (A.symm (yn,k))=(yn,k):=A.apply_symm_apply _
    have score:=VisitTerminalObservedPositionLift.actual f hf hf₀ n hn (A.symm (yn,k)) q hc
    dsimp only at score
    rw [Aeq] at score
    have hY:(A.symm (yn,k)).1.1=yn.1:=by rw [←eX,Aeq]
    change absScore f (A.symm (yn,k)).1 (((bc m d).symm (q,0)).1)+
      fderiv ℝ J (A.symm (yn,k)).1.1 q=_
    rw [←score,←U₀,hY]
  change (fun h:ℝ=>mass (κ yn) R (U q) b χ p h o*(inner ℝ q o+normal (κ yn) R b χ p h q o))=
    (fun h:ℝ=>mass (densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u))))
      (fun k=>R (A₀.symm (yn,k))) (fun k=>U q (A₀.symm (yn,k))) b χ p h o*
        (inner ℝ q o+normal (densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u))))
          (fun k=>R (A₀.symm (yn,k))) b χ p h q o)) at hEq
  rw [←eM,eR,eU] at hEq
  exact hEq
end
end ColdStartV13.VisitTerminalOriginalLowerMassCurve
#print axioms ColdStartV13.VisitTerminalOriginalLowerMassCurve.actual
