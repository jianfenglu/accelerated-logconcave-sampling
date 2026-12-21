import ColdStartV13.VisitTerminalWindowFrameRegular
namespace ColdStartV13.VisitTerminalOriginalWindowRegular
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_mem clip_eq)
open ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw (readKernel)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open scoped ContDiff ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1750000
variable {I K:Type*}[Fintype I][DecidableEq I]
  [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K]
  [MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X

/-- Full analytic Regular record for the same original fixed-N source.
The returned frame retains the exact original marked numerator and prior
map; no construction from unrelated kernels, moment premises, or upper
probability-law substitutions is used. -/
theorem actual (ρ:Measure (X×K))[IsProbabilityMeasure ρ](p:X×K→ℝ)
    (hρ:ρ=densityLaw ((volume:Measure X).prod (volume:Measure K)) p)
    (hp:ContDiff ℝ ω p)(hp0:∀z,0<p z)(hT:TameRatio p 1)(hpR:Relative p p)
    (J:X→ℝ)(hJ:ContDiff ℝ 4 J)(pJ:C1Poly J)(pDJ:C1Poly (fderiv ℝ J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)(jInt:Integrable (fun x=>exp (-J x)) volume)
    (F:X×K→X)(hF:ContDiff ℝ ∞ F)(hFR:Relative (fun z=>p z • F z) p)(iF:MemLp F 2 ρ)(C:X×K→L[ℝ]X)
    {χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2):
    let τ:=VisitPositiveNormalizedFibre.fibre (volume:Measure K) (ENNReal.ofReal ∘ p)
    let κ:=((Kernel.id (α:=X)).prod τ).map C
    let g:=scaledGain χ h
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    let T:=fun q=>(chart C (g q)).symm
    let m:=fun q (z:S)=>∫k:K,pairDensity p (T q (z,k))
    let n:=fun q (z:S)=>∫k:K,pairDensity p (T q (z,k)) • F (T q (z,k)).1
    let φ:=fun q (z:S)=>(m q z)⁻¹ • n q z
    let A:=fun x=>J x+log (∫k:K,p (x,k))
    let L:=fun q (z:S)=>log (m q z)+J z.1+‖z.2‖^2/2+
      log (ColdStartV13.HeatEquation.prefactor X (1-(g q)^2)/(ColdStartV13.HeatEquation.prefactor X 1)^2)
    ∃D:Frame I I,Regular D a v (1/8) (1/2) ∧ D.ν=ρ.fst ∧ D.κ=κ ∧ D.J=J ∧
      D.gain=VisitTerminalWindowTotalize.gain g a v ∧ D.N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
      D.ψ=φ v ∧ D.φ=(φ ∘ clip a v) ∧
      (∀q,(ρ.prod Γ).map (H q)=ρ.fst ⊗ₘ readKernel κ (g q)) ∧ D.μ=(ρ.prod Γ).map (H v) ∧
      D.A=A ∧ (∀q,D.lo v q=L (clip a v q)) ∧ Function.uncurry (D.upper v)=L v:=by
  intro τ κ g H T m n φ A L
  classical
  have hav:a≤v:=by linarith [hv.1]
  have hvc:v∈Icc a v:=⟨hav,le_rfl⟩
  have cl(q:ℝ):clip a v q∈Icc a v:=clip_mem hav q
  obtain ⟨D,hν,hκ,hDJ,hA,hg,hId,hψ,hφ,hPush,hHi,high,W,hPr,am,aLaw,φm,φC,low0,up0⟩:=
    VisitTerminalWindowFixedFrame.actual ρ p hρ hp hp0 hT hpR J (hJ.of_le (by norm_num)) F hF hFR iF C
      hχ hχ' hh hh' ha hv hvp
  obtain ⟨_mτ,_mκ,_law,_ν,_τ,_κ,_push,_log,hm,mC,hNjet,hMjet,hLogJet,_φC,_L₂,_proj⟩:=
    VisitTerminalNativeWindowPinned.actual ρ p hρ hp hp0 hT hpR J F hF hFR iF C hχ hχ' hh hh' ha hv hvp
  let m₀:=m ∘ clip a v
  let n₀:=n ∘ clip a v
  let g₀:=VisitTerminalWindowTotalize.gain g a v
  let c:=fun q=>log (ColdStartV13.HeatEquation.prefactor X (1-(g₀ q)^2)/(ColdStartV13.HeatEquation.prefactor X 1)^2)
  have g₀m:Measurable g₀:=by
    change Measurable (VisitTerminalWindowTotalize.gain (scaledGain χ h) a v)
    rw [←hg]
    exact W.measurable
  have cm:Measurable c:=by
    have r:Measurable (fun t:ℝ=>ColdStartV13.HeatEquation.prefactor X t):=by
      unfold ColdStartV13.HeatEquation.prefactor
      fun_prop
    exact measurable_log.comp ((r.comp (measurable_const.sub (g₀m.pow_const 2))).div_const _)
  have mm:Measurable (Function.uncurry m₀):=(VisitTerminalWindowFieldMeasurable.actual p hp.continuous F hF.continuous C g₀ g₀m).1
  have pos(q:ℝ)(z:S):0<m₀ q z:=hm _ (cl q) z
  have smooth(q:ℝ):ContDiff ℝ ∞ (m₀ q):=(mC _ (cl q)).1
  have bounds:∃b>0,∃B≥0,∀q z,m₀ q z≤B*exp (-b*‖z‖^2):=by
    let P:=pairDensity (E:=X) p
    obtain ⟨hP,_,hPR,_⟩:=VisitTerminalRawSignedGaussianProduct.actual (G:=X) p hp hp0 hpR p (hp.of_le (by simp)) hpR
    obtain ⟨_,⟨B,L,b,d,hB,hL,hb,hd,hU,hLw⟩,_⟩:=VisitTerminalActualCompactGain.actual C
      hχ hχ' hh hh' ha hav hvp P (VisitTerminalObservedImpulseEnvelope.gaussian p hT) P (hP.of_le (by simp)) hPR
    obtain ⟨B₀,hB₀,h⟩:=VisitTerminalWindowGaussianTail.marginal (Icc a v)
      (fun q z=>P (T q z)) hB.le hb
      (fun q _ x=>hP.continuous.comp ((T q).continuous.comp (continuous_const.prodMk continuous_id)))
      (fun q hq z=>(by positivity:0≤L*exp (-d*‖z‖^2)).trans (hLw q hq z)) hU
    exact ⟨b/2,by positivity,B₀,hB₀,fun q=>h _ (cl q)⟩
  have mp(k:ℕ):∃B≥0,∃e:ℕ,∀q z,‖iteratedFDeriv ℝ (k+1) (log ∘ m₀ q) z‖≤B*(1+‖z‖)^e:=by
    obtain ⟨B,hB,e,H⟩:=hLogJet k
    exact ⟨B,hB,e,fun q=>H _ (cl q)⟩
  have φP:∃B≥0,∃e:ℕ,∀q∈Icc a (a+1),∀z:S,‖D.φ q z‖≤B*(1+‖z‖)^e ∧
      ‖fderiv ℝ (D.φ q) z‖≤B*(1+‖z‖)^e:=by
    obtain ⟨_,B,hB,e,H⟩:=VisitTerminalWindowQuotientPoly.uniform (Icc a v) n m
      (fun q hq=>⟨(mC q hq).2,(mC q hq).1⟩) hm hNjet (hMjet 1)
    refine ⟨B,hB,e,fun q _ z=>?_⟩
    rw [hφ]
    exact H _ (cl q) z
  have low(q:ℝ):D.lo v q=(fun z=>log (m₀ q z)+D.J z.1+‖z.2‖^2/2+c q):=by
    rw [low0,hDJ]
    rfl
  have highLog:Function.uncurry (D.upper v)=(fun z=>log (m₀ v z)+D.J z.1+‖z.2‖^2/2+c v):=by
    rw [up0,hDJ]
    simp only [m₀,Function.comp_apply,c,g₀,VisitTerminalWindowTotalize.gain,clip_eq hvc]
    rfl
  have regular:Regular D a v (1/8) (1/2):=VisitTerminalWindowFrameRegular.actual D W high hId
    (by simpa only [hDJ] using hJ) (by simpa only [hDJ] using pJ) (by simpa only [hDJ] using pDJ)
    (by simpa only [hDJ] using jPSD) (by simpa only [hDJ] using jInt)
    hPr am aLaw φm φC φP m₀ c cm mm pos smooth highLog low bounds mp
  exact ⟨D,regular,hν,hκ,hDJ,hg,hId,hψ,hφ,hPush,hHi,hA,low0,up0⟩
end
end ColdStartV13.VisitTerminalOriginalWindowRegular
#print axioms ColdStartV13.VisitTerminalOriginalWindowRegular.actual
