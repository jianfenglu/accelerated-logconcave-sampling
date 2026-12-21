import ColdStartV13.VisitTerminalNativePhaseLogJets
import ColdStartV13.VisitTerminalUnitTaggedDensity
namespace ColdStartV13.VisitTerminalTaggedInputLogJets
open Real Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalUnitSource ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitStackPolynomialLogTransport ColdStartV13.VisitStackPrechartLogProduct
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitTerminalNativePhaseLogJets
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000

/-- Every padded tag uses its true physical read or its own neutral fresh Gaussian.
The log-density on the *original* absolute ambient Haar reference is exactly
 log f(X,QᵀA)-g(X,QᵀA)+g(X)+g(A), not the frozen target's position potential. -/
theorem actual {grid rows d:ℕ}{q L:ℝ}(F:Frame rows q L (Space d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (history:ℕ→ℝ×ℝ)(j H nw time:ℕ)(hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))
    (hi:Function.Injective paths)(ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ:∀i,0≤ζ i)(hζ':∀i,ζ i≤1):
    let n:=(paddedRows grid H nw g₁ g₂).length+1
    let μ:=inputLaw F depth ξ history j H nw time g₁ g₂ paths ζ
    ∃g:State d n→ℝ, μ=densityLaw (vol d n) (fun x=>exp (g x)) ∧ ContDiff ℝ ω g ∧
      ∀k,PolyJets g k (k+1):=by
  intro n μ
  let ν:=phaseLaw F depth ξ history (j+1)
  let : IsProbabilityMeasure ν:=(phaseLaw_hasMoment F depth ξ history (j+1)).1
  let η:=reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags:=actualMixedTags H time g₁ g₂ paths
  let Q:=lift (d:=d) (spareCompletion η)
  let X:=Space d
  let E:=ArraySpace n d
  let T:State d n→L[ℝ]Joint X:=(WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let A:=ContinuousLinearMap.fst ℝ X E
  let B:=ContinuousLinearMap.snd ℝ X E
  obtain ⟨f,he,hp,hω,hjets⟩:=VisitTerminalNativePhaseLogJets.actual F depth hξ history j
  let k:=fun x=>f (T x)/stdDensity (T x)
  have hf:ContDiff ℝ ω f:=by
    rw [show f=(fun x=>exp (log (f x))) from funext (fun x=>(exp_log (hp x)).symm)]
    exact hω.exp
  have hk:ContDiff ℝ 2 k:=(hf.of_le (by simp) |>.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff) (fun x=>(stdDensity_pos _).ne')
  have hkpos(x:State d n):0<k x:=div_pos (hp _) (stdDensity_pos _)
  have hs:=taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ:=reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ hζ'
  have hu:=unit_law ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags) hs Q hQ f (hf.of_le (by simp)) he
  obtain ⟨hout,_,_⟩:=fixed_ambient_density k hk hkpos
  let lf:=fun x=>log (f x)
  let a:=lf ∘ T
  let b:=gaussLog ∘ T
  let c:=gaussLog ∘ A
  let e:=gaussLog ∘ B
  let g:=((a-b)+c)+e
  have ha:ContDiff ℝ ω a:=hω.comp T.contDiff
  have hb:ContDiff ℝ ω b:=gaussLogAnalytic.comp T.contDiff
  have hc:ContDiff ℝ ω c:=gaussLogAnalytic.comp A.contDiff
  have hd:ContDiff ℝ ω e:=gaussLogAnalytic.comp B.contDiff
  refine ⟨g,?_,((ha.sub hb).add hc).add hd,?_⟩
  · have e':(fun z:State d n=>pairDensity stdDensity z*k z)=(fun z=>exp (g z)):=by
      funext z;change stdDensity z.1*stdDensity z.2*(f (T z)/stdDensity (T z))=exp (((log (f (T z))-gaussLog (T z))+gaussLog z.1)+gaussLog z.2)
      rw [exp_add,exp_add,exp_sub,exp_log (hp _),←stdDensity_exp_log,←stdDensity_exp_log,←stdDensity_exp_log];ring
    exact (hu.trans hout).trans (congrArg (densityLaw (vol d n)) e')
  · intro m
    have ga {V:Type}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
        (P:State d n→L[ℝ]V):PolyJets (gaussLog ∘ P) m (m+1):=by
      obtain ⟨K,hK,hbound⟩:=poly_comp gaussLog P gaussLogAnalytic P.contDiff (gaussLog_jet m) (linear P m) P.lipschitzWith
      refine ⟨K,hK,fun t ht ht' z=>(hbound t ht ht' z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg z] : 1≤1+‖z‖) (by omega)) (by linarith))⟩
    obtain ⟨K,hK,hK'⟩:=poly_comp lf T hω T.contDiff (hjets m) (linear T m) T.lipschitzWith
    obtain ⟨J,hJ,hJ'⟩:=ga T
    obtain ⟨L,hL,hL'⟩:=ga A
    obtain ⟨M,hM,hM'⟩:=ga B
    refine ⟨K+J+L+M,by linarith,?_⟩
    intro t ht htm x
    change ‖iteratedFDeriv ℝ t (((a-b)+c)+e) x‖≤_
    rw [iteratedFDeriv_add (f:=(a-b)+c) (g:=e) ((ha.sub hb |>.add hc).of_le (by simp)) (hd.of_le (by simp)),
      iteratedFDeriv_add (f:=a-b) (g:=c) ((ha.sub hb).of_le (by simp)) (hc.of_le (by simp)),
      iteratedFDeriv_sub (f:=a) (g:=b) (ha.of_le (by simp)) (hb.of_le (by simp))]
    have hu:=hK' t ht htm x
    have hv:=hJ' t ht htm x
    have hw:=hL' t ht htm x
    have hr:=hM' t ht htm x
    change ‖iteratedFDeriv ℝ t a x‖≤_ at hu
    change ‖iteratedFDeriv ℝ t b x‖≤_ at hv
    change ‖iteratedFDeriv ℝ t c x‖≤_ at hw
    change ‖iteratedFDeriv ℝ t e x‖≤_ at hr
    change ‖(iteratedFDeriv ℝ t a x-iteratedFDeriv ℝ t b x+iteratedFDeriv ℝ t c x)+iteratedFDeriv ℝ t e x‖≤_
    simp only [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hu hv)) hw)) hr)
end
end ColdStartV13.VisitTerminalTaggedInputLogJets
#print axioms ColdStartV13.VisitTerminalTaggedInputLogJets.actual
