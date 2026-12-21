import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.V0808InitialSideGainClock
import ColdStartV13.VisitGeneralSideFrame
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
import ColdStartV13.ParametricRetainedLikelihood

/-! Regularity constructor on the native compact gain side. Its canonical
prior, marginal and high kernel are determined by the same unit density
as the exact original finite-precision split; no fourth cap or mixed-rate
price is part of the input. The final signed price still needs the
original geometric analytic jets and the actual projected mark. -/
namespace ColdStartV13.V0808GainSameSideRegular
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open ColdStartV13.V0808GainConditionalHaar.RowMass (rowMass rowMass_pos rowMass_continuous)
open ColdStartV13.V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open ColdStartV13.V0808GainUpperSideThinRelativeDensity (positionOffset)
open ColdStartV13.V0808GainSameLawObservation (observeKernel observeKernel_apply observeKernel_markov)
open ColdStartV13.VisitGeneralSideFrame (Frame Regular)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.V0808InitialSideFrame (gain chart lower_gain)
open ColdStartV13.VisitGainTimePhysicalGainChart (speed)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 16
variable {d n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
local notation "X" => Space d
local notation "S" => State d n
local notation "Y" => X×X

def frame (c v : ℝ) (j : Fin n) (side : ArraySpace n d)
    (f : S→ℝ) [IsMarkovKernel (canonicalSpare j f)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (J : X→ℝ) (jC : ContDiff ℝ 2 J)
    (N : X→V K→L[ℝ]X) (ψ : Y→V K) (φ : ℝ→Y→V K) : Frame (Fin d) K :=
  let Q := (canonicalSpare j f).comap (fun x=>(x,side)) (measurable_id.prodMk measurable_const)
  { ν := ν
    κ := Q
    Hi := observeKernel Q (gain c v)
    prob := inferInstance
    priorMark := inferInstance
    highMark := observeKernel_markov _ _
    J := J
    A := positionOffset j side f (sideTotal j side f) J
    J2 := jC
    N := N
    ψ := ψ
    φ := φ
    gain := gain c
    speed := speed c }

omit [DecidableEq K] in
private theorem mark_measurable (φ : ℝ→Y→V K)
    (hφ : Measurable (Function.uncurry φ)) (hD : ∀p,Differentiable ℝ (φ p)) :
    Measurable (fun q : ℝ×Y=>fderiv ℝ (φ q.1) q.2) ∧
    Measurable (fun q : ℝ×Y=>VisitHardCorrectionWindow.jac
      (fun o=>φ q.1 (q.2.1,o)) q.2.2) := by
  have hF := VisitTerminalSpatialParamMeas.fderiv_joint φ hφ hD
  let R := ContinuousLinearMap.inr ℝ X X
  have hJ : Measurable (fun q : ℝ×Y=>((fderiv ℝ (φ q.1) q.2).comp R)) :=
    ((compL ℝ X Y (V K)).flip R).continuous.measurable.comp hF
  have he(q : ℝ×Y) :
      fderiv ℝ (fun o=>φ q.1 (q.2.1,o)) q.2.2=(fderiv ℝ (φ q.1) q.2).comp R := by
    have h : HasFDerivAt (fun o : X=>(q.2.1,o)) R q.2.2 :=
      (hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2)
    exact ((hD q.1 q.2).hasFDerivAt.comp q.2.2 h).fderiv
  refine ⟨hF,?_⟩
  simp_rw [VisitHardCorrectionWindow.jac,he]
  exact Finset.measurable_sum _ (fun i _=>
    (((ContinuousLinearMap.apply ℝ (V K) (GaussianSobolev.basisDir i)).continuous.measurable.comp hJ).norm.pow_const 2))

omit [DecidableEq K] in
theorem fixed {c a v : ℝ} (hc : 0≤c) (h1 : c≤1/128)
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (j : Fin n) (side : ArraySpace n d)
    (f : S→ℝ) [IsMarkovKernel (canonicalSpare j f)] (hf : TameRatio f 1)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ν=densityLaw volume (fun x=>rowMass j side f x/sideTotal j side f))
    (J : X→ℝ) (jC : ContDiff ℝ 4 J) (jP : C1Poly J) (jdP : C1Poly (fderiv ℝ J))
    (convex : ∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (refI : Integrable (fun x=>Real.exp (-J x)) volume)
    (N : X→V K→L[ℝ]X) (mat : ContDiff ℝ 2 N) (polyN : C1Poly N)
    (contract : ∀x,‖N x‖≤1)
    (ψ : Y→V K) (φ : ℝ→Y→V K) (mφ : Measurable (Function.uncurry φ))
    (fC : ∀p,ContDiff ℝ 2 (φ p)) (markP : ∀p,C1Poly (φ p))
    (hMarkBound : ∃m : ℕ,∃Dφ≥0,∀p∈Icc a (a+1),∀z,‖fderiv ℝ (φ p) z‖≤Dφ*(1+‖z‖)^m) :
    let R := frame c v j side f ν J (jC.of_le (by norm_num)) N ψ φ
    let U := fun p=>Function.uncurry (relativeJointLog R.κ R.A (absoluteGain c p))
    ProjectedMark R.ν R.Hi a (time R.gain v) R.ψ R.φ →
    (∀p:ℝ,10≤p→ContDiff ℝ 4 (U p) ∧ C1Poly (fderiv ℝ (U p)) ∧ ContDiff ℝ 2 (posScore (U p)) ∧
      C1Poly (posScore (U p)) ∧ ∃b>0,∃A≥0,∀z:Y,Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U p z))≤
          A*Real.exp (-b*‖z‖^2)) →
    (∃k : ℕ, ∃A≥1,∀p∈Icc a v,ContDiff ℝ 3 (momScore (U p)) ∧
      ∀i≤3,∀z:Y,‖iteratedFDeriv ℝ i (momScore (U p)) z‖≤A*(1+‖z‖)^k) →
      Regular R a v (1/8) (1/2) := by
  intro R U projected regularJets uniformJets
  have clock : VisitGeneralGainMatrix.Chart R.gain R.speed a v (1/8) (1/2) := chart hc h1 ha hv
  have high (x : X) : R.Hi x=RetainedWarmLikelihood.retainedLaw (R.κ x) (R.gain v) :=
    observeKernel_apply R.κ (R.gain v) x
  have hpV : 10≤v := by linarith only [ha,hv.1]
  have hUpper : Function.uncurry (R.upper v)=U v := by
    change Function.uncurry (relativeJointLog R.κ R.A (absoluteGain c (max 10 v)))=_
    rw [max_eq_right hpV]
  have hLower (p:ℝ) : R.lo v p=U (max 10 p) := by
    change Function.uncurry (relativeJointLog R.κ R.A (Real.exp (-time (gain c) v p)*gain c v))=_
    rw [lower_gain hc h1]
  have loEq (p:ℝ) (hp:p∈Icc a (a+1)) : R.lo v p=U p := by
    rw [hLower,max_eq_right (ha.trans hp.1)]
  change TameRatio f 1 at hf
  obtain ⟨cF,F₀,L₀,b₀,_,_,hF₀,hL₀,hb₀,_,_,up,lo,_⟩ := hf
  have pos (z:S) : 0<f z := (mul_pos hL₀ (Real.exp_pos _)).trans_le (lo z)
  let total:=sideTotal j side f
  have ht₀:0<total:=sideTotal_pos j side f cF.continuous pos hF₀ hb₀ up
  have rowP:=rowMass_pos j side f cF.continuous pos hF₀ hb₀ up
  have rowC:=rowMass_continuous j side f cF.continuous pos hF₀ hb₀ up
  have mA:Measurable R.A := (rowC.measurable.div_const total).log.add jC.continuous.measurable
  have marg:R.ν=volume.withDensity (fun x=>ENNReal.ofReal (Real.exp (R.A x-R.J x))) := by
    change ν=_
    rw [hν]
    apply congrArg (Measure.withDensity volume)
    funext x
    change ENNReal.ofReal (rowMass j side f x/total)=
      ENNReal.ofReal (Real.exp (Real.log (rowMass j side f x/total)+R.J x-R.J x))
    rw [add_sub_cancel_right,Real.exp_log (div_pos (rowP x) ht₀)]
  have loJet(p:ℝ):ContDiff ℝ 4 (R.lo v p) := (hLower p).symm ▸ (regularJets _ (le_max_left _ _)).1
  let Q : Kernel (ℝ × X) X :=R.κ.comap (Prod.snd:ℝ×X→X) measurable_snd
  let gp:=fun q:ℝ×X=>gain c q.1
  have mg:Measurable gp:=clock.measurable.comp measurable_fst
  have mU:Measurable (Function.uncurry (R.lo v)) := by
    have mh:=ParametricRetainedLikelihood.parametric_ell_measurable Q mg
    let E:=fun z:ℝ×Y=>((z.1,z.2.1),z.2.2)
    have me:Measurable E:=by fun_prop
    have eq:Function.uncurry (R.lo v)=fun q:ℝ×Y=>R.A q.2.1+
        RetainedWarmLikelihood.ell (Q (E q).1) (gp (E q).1) (E q).2 := by
      funext z
      change R.lo v z.1 z.2=_
      rw [hLower]; rfl
    rw [eq]
    exact (mA.comp (measurable_fst.comp measurable_snd)).add (mh.comp me)
  obtain ⟨mW,mW1,mW2,mW3,mU₀,mU₁⟩:=VisitTerminalWindowJetMeasurable.actual (R.lo v) mU loJet
  obtain ⟨mφD,mφJ⟩:=mark_measurable R.φ mφ (fun p=>(fC p).differentiable (by norm_num))
  have hUp:=regularJets v hpV
  obtain ⟨b,hb,A₀,hA₀,tail⟩:=hUp.2.2.2.2
  obtain ⟨k,W,hW,Wb⟩:=uniformJets
  let WV:=fun p=>momScore (R.lo v p)
  have wC(p:ℝ)(hp:p∈Icc a (a+1)):ContDiff ℝ 3 (WV p) := by
    have h := (Wb p ⟨hp.1,by linarith only [hp.2,hv.1]⟩).1
    simpa only [WV,loEq p hp] using h
  have bw(p:ℝ)(hp:p∈Icc a (a+1))(z:Y):
      ‖WV p z‖≤W*(1+‖z‖)^k ∧ ‖fderiv ℝ (WV p) z‖≤W*(1+‖z‖)^k ∧
      ‖fderiv ℝ (fderiv ℝ (WV p)) z‖≤W*(1+‖z‖)^k ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (WV p))) z‖≤W*(1+‖z‖)^k := by
    have H:∀i≤3,‖iteratedFDeriv ℝ i (WV p) z‖≤W*(1+‖z‖)^k := by
      intro i hi
      simpa only [WV,loEq p hp] using (Wb p ⟨hp.1,by linarith only [hp.2,hv.1]⟩).2 i hi z
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using H 0 (by decide)
    · simpa only [norm_iteratedFDeriv_one] using H 1 (by decide)
    · simpa only [←norm_iteratedFDeriv_one (fderiv ℝ (WV p)),norm_iteratedFDeriv_fderiv] using H 2 (by decide)
    · simpa only [←norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ (WV p))),norm_iteratedFDeriv_fderiv] using H 3 (by decide)
  have hUpperP : C1Poly (fderiv ℝ (Function.uncurry (R.upper v))) := hUpper.symm ▸ hUp.2.1
  obtain ⟨DJ,hDJ,nJ,pJ⟩:=jdP.2.2
  obtain ⟨DN,hDN,nN,pN⟩:=polyN.2.2
  obtain ⟨DU,hDU,nU,pU⟩:=hUpperP.2.1
  let P:=DJ+DN+DU+W
  let m:=nJ+nN+nU+k
  have pm:0≤P:=by dsimp [P];linarith
  have large(x b':ℝ)(i:ℕ)(hx:1≤x)(hh:b'≤P)(hi:i≤m):b'*x^i≤P*x^m :=
    mul_le_mul hh (pow_le_pow_right₀ hx hi) (pow_nonneg (zero_le_one.trans hx) _) pm
  refine ⟨clock,high,convex,mat,contract,refI,jP,polyN,projected,mφ,mφJ,mφD,
    hMarkBound,mA,marg,?_,?_,fun p _=>(loJet p).of_le (by norm_num),
    wC,mW,mW1,mW2,mW3,?_,?_,mU₀,mU₁,?_⟩
  · exact ⟨b,hb,A₀,hA₀,ae_of_all _ (fun z=>by
      have hEq:=congrFun hUpper z
      change Real.exp (-R.J z.1)*(stdDensity z.2*Real.exp (Function.uncurry (R.upper v) z))≤_
      rw [hEq]
      exact tail z)⟩
  · rw [hUpper]
    exact hUp.1.of_le (by norm_num)
  · refine ⟨m,P,pm,fun x=>(pJ x).trans (large _ _ _ (by linarith [norm_nonneg x]) (by dsimp [P];linarith) (by dsimp [m];omega)),
      fun x=>(pN x).trans (large _ _ _ (by linarith [norm_nonneg x]) (by dsimp [P];linarith) (by dsimp [m];omega)),
      fun x=>(pU x).trans (large _ _ _ (by linarith [norm_nonneg x]) (by dsimp [P];linarith) (by dsimp [m];omega)),?_⟩
    intro p hp z
    have h:=bw p hp z
    have bnd:=large (1+‖z‖) W k (by linarith [norm_nonneg z]) (by dsimp [P];linarith) (by dsimp [m];omega)
    exact ⟨h.1.trans bnd,h.2.1.trans bnd,h.2.2.1.trans bnd,h.2.2.2.trans bnd⟩
  · intro p hp
    have h:=regularJets p (ha.trans hp.1)
    refine ⟨(loJet p).of_le (by norm_num),fC p,?_,markP p,?_,(wC p hp).of_le (by norm_num),
      ⟨W,by linarith,k,fun z=>(bw p hp z).2.1⟩⟩
    · rw [loEq p hp];exact h.2.2.1
    · rw [loEq p hp];exact h.2.2.2.1
  · refine ⟨?_,?_,mW1,mW2,⟨W,by linarith,k,fun p hp z=>⟨(bw p hp z).2.1,(bw p hp z).2.2.1⟩⟩⟩
    · intro p hp
      obtain ⟨bp,hbp,cp,hcp,tailp⟩:=(regularJets p (ha.trans hp.1)).2.2.2.2
      refine ⟨bp,hbp,cp,hcp,ae_of_all _ (fun z=>?_)⟩
      rw [loEq p hp]
      change Real.exp (Real.log (stdDensity z.2)-R.J z.1+U p z)≤_
      rw [Real.exp_add,Real.exp_sub,Real.exp_log (stdDensity_pos _)]
      have H:=tailp z
      rw [Real.exp_neg] at H
      have hJ : R.J z.1=J z.1 := rfl
      rw [hJ]
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using H
    · intro p hp
      rw [loEq p hp]
      exact (regularJets p (ha.trans hp.1)).2.1.2.1

end
end ColdStartV13.V0808GainSameSideRegular

#assert_standard_axioms ColdStartV13.V0808GainSameSideRegular.fixed
#print axioms ColdStartV13.V0808GainSameSideRegular.fixed
