import ColdStartV13.VisitTerminalWindowFixedFrame
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
namespace ColdStartV13.VisitTerminalWindowFrameRegular
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly)
open ColdStartV13.VisitHardActualSource (WindowJets)
open ColdStartV13.VisitHardJointCorrection (Primitive)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open scoped ContDiff ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 40
set_option synthInstance.maxSize 4096
variable {I:Type*}[Fintype I][DecidableEq I]
local notation "X" => V I
local notation "S" => X×X

omit [DecidableEq I] in
private theorem logPoly (G:S→ℝ)(hG:ContDiff ℝ ∞ G)
    (h₁:Poly (fun z=>iteratedFDeriv ℝ 1 G z))(h₂:Poly (fun z=>iteratedFDeriv ℝ 2 G z)):
    C1Poly (fderiv ℝ G):=by
  refine ⟨hG.fderiv_right (m:=1) (by simp),?_,?_⟩
  · obtain ⟨B,hB,k,e⟩:=h₁
    exact ⟨B,hB,k,fun x=>by simpa only [norm_iteratedFDeriv_one] using e x⟩
  · obtain ⟨B,hB,k,e⟩:=h₂
    refine ⟨B,hB,k,fun x=>?_⟩
    simpa only [←norm_iteratedFDeriv_one (fderiv ℝ G),norm_iteratedFDeriv_fderiv] using e x

/-- Analytic construction of all primitive Regular fields from the exact
positive Haar mass and signed mark on the SAME window. No per-side fourth
moment, derivative payoff, or conditional moment bound is an input. -/
theorem actual (D:Frame I I){a v σ η:ℝ}
    (w:VisitGeneralGainMatrix.Chart D.gain D.speed a v σ η)
    (hHi:∀x,D.Hi x=retainedLaw (D.κ x) (D.gain v))
    (hId:D.N=(fun _=>ContinuousLinearMap.id ℝ X))
    (jC:ContDiff ℝ 4 D.J)(jP:C1Poly D.J)(jdP:C1Poly (fderiv ℝ D.J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ D.J) x z z)
    (jInt:Integrable (fun x=>exp (-D.J x)) volume)
    (hPr:VisitGeneralActualEasyRead.ProjectedMark D.ν D.Hi a (time D.gain v) D.ψ D.φ)
    (hA:Measurable D.A)(hν:D.ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (D.A x-D.J x))))
    (hmφ:Measurable (Function.uncurry D.φ))(hφ:∀q,ContDiff ℝ ∞ (D.φ q))
    (pφ:∃B≥0,∃n:ℕ,∀q∈Icc a (a+1),∀z:S,‖D.φ q z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (D.φ q) z‖≤B*(1+‖z‖)^n)
    (m:ℝ→S→ℝ)(c:ℝ→ℝ)(cm:Measurable c)(mm:Measurable (Function.uncurry m))
    (m0:∀q z,0<m q z)(mC:∀q,ContDiff ℝ ∞ (m q))
    (upper:Function.uncurry (D.upper v)=(fun z=>log (m v z)+D.J z.1+‖z.2‖^2/2+c v))
    (lower:∀q,D.lo v q=(fun z=>log (m q z)+D.J z.1+‖z.2‖^2/2+c q))
    (hTail:∃b>0,∃B≥0,∀q z,m q z≤B*exp (-b*‖z‖^2))
    (mp:∀k:ℕ,∃B≥0,∃n:ℕ,∀q z,‖iteratedFDeriv ℝ (k+1) (log ∘ m q) z‖≤B*(1+‖z‖)^n):
    Regular D a v σ η:=by
  let G:=fun q=>log ∘ m q
  have gC(q:ℝ):ContDiff ℝ ∞ (G q):=(mC q).log (fun z=>(m0 q z).ne')
  have gP(q:ℝ):C1Poly (fderiv ℝ (G q)):=by
    apply logPoly (G q) (gC q)
    · obtain ⟨B,hB,k,e⟩:=mp 0
      exact ⟨B,hB,k,e q⟩
    · obtain ⟨B,hB,k,e⟩:=mp 1
      exact ⟨B,hB,k,e q⟩
  have L4(q:ℝ):ContDiff ℝ 4 (D.lo v q):=by
    rw [lower]
    exact ((((gC q).of_le (by simp)).add (jC.comp contDiff_fst)).add
      ((contDiff_snd.norm_sq ℝ).div_const _)).add contDiff_const
  have mL:Measurable (fun q:ℝ×S=>D.lo v q.1 q.2):=by
    simp_rw [lower]
    exact (((measurable_log.comp mm).add (jC.continuous.measurable.comp
      (measurable_fst.comp measurable_snd))).add
      (((measurable_snd.comp measurable_snd).norm.pow_const 2).div_const _)).add (cm.comp measurable_fst)
  obtain ⟨mW,mW1,mW2,mW3,mU,mU1⟩:=VisitTerminalWindowJetMeasurable.actual (D.lo v) mL L4
  obtain ⟨mF,mF1⟩:=VisitTerminalWindowJetMeasurable.mark D.φ hmφ (fun q=>(hφ q).differentiable (by simp))
  let Lw:=fun q=>momScore (D.lo v q)
  have hMs:=VisitTerminalWindowMomentumJets.uniform (Set.univ:Set ℝ) (D.lo v) G D.J c
    (jC.of_le (by norm_num)) (fun q _=>gC q) (fun q _=>congrFun (lower q))
    (fun k=>by obtain ⟨B,hB,n,e⟩:=mp k;exact ⟨B,hB,n,fun q _=>e q⟩)
  have wP(k:ℕ):∃B≥0,∃n:ℕ,∀q z,‖iteratedFDeriv ℝ k (Lw q) z‖≤B*(1+‖z‖)^n:=by
    obtain ⟨B,hB,n,e⟩:=hMs.2 k
    exact ⟨B,hB,n,fun q=>e q trivial⟩
  choose B hB n wBounds using wP
  have Wj(q:ℝ)(z:S):
      ‖Lw q z‖≤B 0*(1+‖z‖)^(n 0) ∧
      ‖fderiv ℝ (Lw q) z‖≤B 1*(1+‖z‖)^(n 1) ∧
      ‖fderiv ℝ (fderiv ℝ (Lw q)) z‖≤B 2*(1+‖z‖)^(n 2) ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Lw q))) z‖≤B 3*(1+‖z‖)^(n 3):=by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using wBounds 0 q z
    · simpa only [norm_iteratedFDeriv_one] using wBounds 1 q z
    · simpa only [←norm_iteratedFDeriv_one (fderiv ℝ (Lw q)),norm_iteratedFDeriv_fderiv] using wBounds 2 q z
    · simpa only [←norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ (Lw q))),norm_iteratedFDeriv_fderiv] using wBounds 3 q z
  have position(q:ℝ):ContDiff ℝ 3 (D.lo v q) ∧ C1Poly (fderiv ℝ (D.lo v q)) ∧
      ContDiff ℝ 2 (posScore (D.lo v q)) ∧ C1Poly (posScore (D.lo v q)):=by
    rw [lower]
    exact VisitTerminalWindowPositionJets.actual (G q) D.J (c q)
      ((gC q).of_le (by simp)) (jC.of_le (by norm_num)) (gP q) jdP
  have upperP:ContDiff ℝ 3 (Function.uncurry (D.upper v)) ∧ C1Poly (fderiv ℝ (Function.uncurry (D.upper v))):=by
    rw [upper,←lower v]
    exact ⟨(position v).1,(position v).2.1⟩
  obtain ⟨b,hb,A,hA₀,tails⟩:=hTail
  let k:=fun q=>((sqrt (2*Real.pi))⁻¹^Module.finrank ℝ X)*exp (c q)
  have kn(q:ℝ):0≤k q:=by dsimp [k];positivity
  have ht1(q:ℝ):∀z,exp (ColdStartV13.VisitHardSignedPosition.lowerLog D.J
      ColdStartV13.VisitHardActualLowerLaw.refLog (D.lo v q) z)≤(k q*A)*exp (-b*‖z‖^2):=by
    intro z
    rw [(VisitTerminalWindowGaussianTail.two_refs D.J (D.lo v q) (m q) (c q) (m0 q) (congrFun (lower q))).2 z]
    exact (mul_le_mul_of_nonneg_left (tails q z) (kn q)).trans_eq (by ring)
  have ht2:∀z:S,exp (-D.J z.1)*(ColdStartV13.VisitActualGaussianScoreEnvelope.stdDensity z.2*
      exp (D.upper v z.1 z.2))≤(k v*A)*exp (-b*‖z‖^2):=by
    intro z
    change exp (-D.J z.1)*(ColdStartV13.VisitActualGaussianScoreEnvelope.stdDensity z.2*
      exp (Function.uncurry (D.upper v) z)) ≤ _
    rw [(VisitTerminalWindowGaussianTail.two_refs D.J (Function.uncurry (D.upper v)) (m v) (c v) (m0 v)
      (congrFun upper)).1 z]
    exact (mul_le_mul_of_nonneg_left (tails v z) (kn v)).trans_eq (by ring)
  obtain ⟨DJ,hDJ,nJ,HJ⟩:=jdP.2.2
  obtain ⟨DU,hDU,nU,HU⟩:=upperP.2.2.1
  let n₁:=nJ+nU+n 0+n 1+n 2+n 3
  let B₁:=DJ+DU+B 0+B 1+B 2+B 3
  have nB:0≤B₁:=by dsimp [B₁];linarith [hB 0,hB 1,hB 2,hB 3]
  have larger (r b₀:ℝ)(i:ℕ)(hr:1≤r)(hB₀:b₀≤B₁)(hi:i≤n₁):
      b₀*r^i≤B₁*r^n₁:=
    mul_le_mul hB₀ (pow_le_pow_right₀ hr hi) (pow_nonneg (zero_le_one.trans hr) _) nB
  have b0:B 0≤B₁:=by dsimp [B₁];linarith [hB 1,hB 2,hB 3]
  have b1:B 1≤B₁:=by dsimp [B₁];linarith [hB 0,hB 2,hB 3]
  have b2:B 2≤B₁:=by dsimp [B₁];linarith [hB 0,hB 1,hB 3]
  have b3:B 3≤B₁:=by dsimp [B₁];linarith [hB 0,hB 1,hB 2]
  have Bn(q:ℝ)(z:S):
      ‖Lw q z‖≤B₁*(1+‖z‖)^n₁ ∧
      ‖fderiv ℝ (Lw q) z‖≤B₁*(1+‖z‖)^n₁ ∧
      ‖fderiv ℝ (fderiv ℝ (Lw q)) z‖≤B₁*(1+‖z‖)^n₁ ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (Lw q))) z‖≤B₁*(1+‖z‖)^n₁:=by
    obtain ⟨w0,w1,w2,w3⟩:=Wj q z
    exact ⟨w0.trans (larger (1+‖z‖) (B 0) (n 0) (by linarith [norm_nonneg z]) b0 (by dsimp [n₁];omega)),
      w1.trans (larger (1+‖z‖) (B 1) (n 1) (by linarith [norm_nonneg z]) b1 (by dsimp [n₁];omega)),
      w2.trans (larger (1+‖z‖) (B 2) (n 2) (by linarith [norm_nonneg z]) b2 (by dsimp [n₁];omega)),
      w3.trans (larger (1+‖z‖) (B 3) (n 3) (by linarith [norm_nonneg z]) b3 (by dsimp [n₁];omega))⟩
  have jN:C1Poly D.N:=by
    rw [hId]
    refine ⟨contDiff_const, ⟨‖ContinuousLinearMap.id ℝ X‖,norm_nonneg _,0,?_⟩,⟨0,le_rfl,0,?_⟩⟩
    · intro z;simp
    · intro z;simp
  obtain ⟨Dφ,hDφ,nφ,Qφ⟩:=pφ
  have jNc:ContDiff ℝ 2 D.N:=by rw [hId];exact contDiff_const
  refine ⟨w,hHi,jPSD,jNc,?_,jInt,jP,jN,hPr,hmφ,mF1,mF,
    ⟨nφ,Dφ,hDφ,fun q hq z=>(Qφ q hq z).2⟩,hA,hν,
    ⟨b,hb,k v*A,mul_nonneg (kn v) hA₀,ae_of_all _ ht2⟩,upperP.1.of_le (by norm_num),
    (fun q _=>(L4 q).of_le (by norm_num)),(fun q _=>(hMs.1 q trivial).of_le (by simp)),
    mW,mW1,mW2,mW3,?_,?_,mU,mU1,?_⟩
  · intro x
    rw [hId]
    exact norm_id_le
  · refine ⟨n₁,B₁,nB,?_,?_,?_,fun q _ z=>Bn q z⟩
    · exact fun x=>(HJ x).trans (larger (1+‖x‖) DJ nJ (by linarith [norm_nonneg x])
      (by dsimp [B₁];linarith [hDU,hB 0,hB 1,hB 2,hB 3]) (by dsimp [n₁];omega))
    · intro x
      rw [hId,fderiv_const_apply,norm_zero]
      positivity
    · exact fun z=>(HU z).trans (larger (1+‖z‖) DU nU (by linarith [norm_nonneg z])
      (by dsimp [B₁];linarith [hDJ,hB 0,hB 1,hB 2,hB 3]) (by dsimp [n₁];omega))
  · intro q hq
    have f1:C1Poly (D.φ q):=⟨(hφ q).of_le (by simp),
      ⟨Dφ,hDφ,nφ,fun z=>(Qφ q hq z).1⟩,⟨Dφ,hDφ,nφ,fun z=>(Qφ q hq z).2⟩⟩
    exact ⟨(L4 q).of_le (by norm_num),(hφ q).of_le (by simp),(position q).2.2.1,
      f1,(position q).2.2.2,(hMs.1 q trivial).of_le (by simp),⟨B 1,hB 1,n 1,fun z=>(Wj q z).2.1⟩⟩
  · exact ⟨fun q _=>⟨b,hb,k q*A,mul_nonneg (kn q) hA₀,ae_of_all _ (ht1 q)⟩,
      (fun q _=>(position q).2.1.2.1),mW1,mW2,⟨B₁,nB,n₁,fun q _ z=>⟨(Bn q z).2.1,(Bn q z).2.2.1⟩⟩⟩
end
end ColdStartV13.VisitTerminalWindowFrameRegular
#print axioms ColdStartV13.VisitTerminalWindowFrameRegular.actual
