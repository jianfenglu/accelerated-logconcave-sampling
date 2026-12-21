import ColdStartV13.VisitTerminalNativePhaseLogJets
import ColdStartV13.VisitTerminalTaggedInputLogJets
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitObservedPhaseDensityEnvelope
namespace ColdStartV13.V0806FiniteInputLogJets
open Real Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitObservedPhaseDensityEnvelope ColdStartV13.VisitJointPhaseDensityEnvelope
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.RelativeDeBruijn
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitStackFiniteJetEnvelope ColdStartV13.VisitStackPolynomialLogTransport
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitTerminalHeatMomentRatio
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000
open ColdStartV13.VisitTerminalNativePhaseLogJets (hilbert)

/-- Finite Gaussian precision, using the actual joint Gaussian refresh rather
than identifying its law with the unit-precision endpoint. -/
theorem joint {rows d:ℕ}{q L:ℝ}(F:Frame rows q L (Space d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (history:ℕ→ℝ×ℝ)(j:ℕ) {β : ℝ} (hβ : 0≤β) (hβ1 : β≤1) :
    let μ:=phaseLaw F depth ξ history (j+1)
    ∃f:Joint (Space d)→ℝ, (momentumObservedLaw μ β (sqrt (1-β^2))).map (WithLp.toLp 2)=densityLaw volume f ∧ (∀y,0<f y) ∧
      ContDiff ℝ ω (fun x=>log (f x)) ∧ ∀n,PolyJets (fun x=>log (f x)) n (n+1):=by
  intro μ
  let b:=length (history j).1 (history j).2
  let η:=sqrt (1-β^2/(1+ξ))
  let W:=observationWhiteEquiv (E:=Space d) (length_pos (history j).1 (history j).2)
    (physical_observation_variance hξ hβ hβ1).1
  let prior:=beforeNoiseLaw (phaseLaw F depth ξ history j) (baseLaw rows (depth+1) d) b (frozenImpulse F depth (history j).1 (history j).2)
  let ρ:=prior.map (latentWhite b ξ β η)
  let : IsProbabilityMeasure μ:=(phaseLaw_hasMoment F depth ξ history (j+1)).1
  let : IsProbabilityMeasure (phaseLaw F depth ξ history j):=(phaseLaw_hasMoment F depth ξ history j).1
  obtain ⟨_,hF⟩:=frozenImpulse_lipschitz F depth (history j).1 (history j).2
  let : IsProbabilityMeasure prior:=beforeNoiseLaw_probability _ _ b hF
  have hm:Measurable (latentWhite (E:=Space d) b ξ β η):=(WithLp.measurable_toLp _ _).comp (by fun_prop)
  let : IsProbabilityMeasure ρ:=(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  let f:=fun y=>abs W.toContinuousLinearMap.det * density ρ 1 (W y)
  let g:=fun x=>log (density ρ 1 x)
  let c:=log |W.toContinuousLinearMap.det|
  obtain ⟨H,_,hp,_⟩:=actual_observed_phase_density_envelope F depth hξ history j hβ hβ1
  have hdet:W.toContinuousLinearMap.det≠0:=by
    change LinearMap.det W.toLinearEquiv.toLinearMap≠0
    have h:(↑W.toLinearEquiv.det:ℝ)≠0:=W.toLinearEquiv.det.ne_zero
    simpa only [LinearEquiv.coe_det] using h
  have eq:(fun x=>log (f x))=(g ∘ W.toContinuousLinearMap)-(fun _=>-c):=by
    funext x;change log (abs W.toContinuousLinearMap.det * density ρ 1 (W x))=g (W x)- -c
    rw [Real.log_mul (abs_ne_zero.mpr hdet) ((gaussian_density_contDiff_pos ρ zero_lt_one).2 _).ne',sub_neg_eq_add,add_comm]
  have hg:ContDiff ℝ ω (g ∘ W.toContinuousLinearMap):=(hilbert ρ 0).1.comp W.toContinuousLinearMap.contDiff
  refine ⟨f,H,hp,?_,?_⟩
  · rw [eq];exact hg.sub contDiff_const
  · intro n
    obtain ⟨B,hB,hK⟩:=poly_comp g W.toContinuousLinearMap (hilbert ρ n).1 W.toContinuousLinearMap.contDiff (hilbert ρ n).2
      (linear W.toContinuousLinearMap n) W.toContinuousLinearMap.lipschitzWith
    refine ⟨B,hB,?_⟩
    intro k hk hkn y
    rw [eq,positive_sub_const _ hg _ (by omega : 0<k)]
    exact hK k hk hkn y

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
open ColdStartV13.VisitNativeAncestralDensity (rawLaw)
open ColdStartV13.VisitActualMovingGainLikelihood (native_likelihood_from_retained)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
theorem actual {grid rows d:ℕ}{q L:ℝ}(F:Frame rows q L (Space d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (history:ℕ→ℝ×ℝ)(j H nw time:ℕ)(hg:1≤grid)(g₁ g₂:ℝ)(paths:Fin nw→List (Edge grid))
    (hi:Function.Injective paths)(ζ:Fin (paddedRows grid H nw g₁ g₂).length→ℝ)(hζ:∀i,0≤ζ i)(hζ':∀i,ζ i≤1) {p : ℝ} (hp : 10≤p):
    let n:=(paddedRows grid H nw g₁ g₂).length+1
    let μ:=rawLaw F depth ξ history j H nw time g₁ g₂ paths ζ p
    ∃g:State d n→ℝ, μ=densityLaw (vol d n) (fun x=>exp (g x)) ∧ ContDiff ℝ ω g ∧
      ∀k,PolyJets g k (k+1):=by
  intro n μ
  let ν:=phaseLaw F depth ξ history (j+1)
  let : IsProbabilityMeasure ν:=(phaseLaw_hasMoment F depth ξ history (j+1)).1
  let η:=reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let β:=precisionGain p
  let Q:=lift (d:=d) (observedColumn (spareCompletion η) (Fin.last _) β)
  let X:=Space d
  let E:=ArraySpace n d
  let T:State d n→L[ℝ]Joint X:=(WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  let A:=ContinuousLinearMap.fst ℝ X E
  let B:=ContinuousLinearMap.snd ℝ X E
  obtain ⟨hb,_,hb1⟩:=precisionGain_bounds hp
  have hβ1 : β≤1 := (sq_le_sq₀ hb.le (by norm_num : 0 ≤ (1:ℝ))).1 (by simpa using hb1)
  obtain ⟨f,he,hfpos,hω,hjets⟩:=joint F depth hξ history j hb.le hβ1
  let k:=fun x=>f (T x)/stdDensity (T x)
  have hf:ContDiff ℝ ω f:=by
    rw [show f=(fun x=>exp (log (f x))) from funext (fun x=>(exp_log (hfpos x)).symm)]
    exact hω.exp
  have hk:ContDiff ℝ 2 k:=(hf.of_le (by simp) |>.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff) (fun x=>(stdDensity_pos _).ne')
  have hkpos(x:State d n):0<k x:=div_pos (hfpos _) (stdDensity_pos _)
  have hu : μ=densityLaw ((stdGaussian X).prod (stdGaussian E)) k :=
    native_likelihood_from_retained ν H nw time hg g₁ g₂ paths hi ζ hζ hζ' hp f hf.continuous.measurable he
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
      rw [exp_add,exp_add,exp_sub,exp_log (hfpos _),←stdDensity_exp_log,←stdDensity_exp_log,←stdDensity_exp_log];ring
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
end ColdStartV13.V0806FiniteInputLogJets
#print axioms ColdStartV13.V0806FiniteInputLogJets.joint
#print axioms ColdStartV13.V0806FiniteInputLogJets.actual
