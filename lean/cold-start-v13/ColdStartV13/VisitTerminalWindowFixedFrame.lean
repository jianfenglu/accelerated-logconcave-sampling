import ColdStartV13.VisitTerminalNativeWindowPinned
import ColdStartV13.VisitTerminalWindowTotalize
import ColdStartV13.VisitTerminalWindowFieldMeasurable
namespace ColdStartV13.VisitTerminalWindowFixedFrame
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw (readKernel readKernel_apply)
open ColdStartV13.VisitTerminalWindowTotalize (clip clip_mem clip_eq same_gain same_time all_time)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ContDiff ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1600000
variable {I K:Type*}[Fintype I]
  [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K]
  [MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X

/-- The literal fixed-N #89 frame: true normalized conditional kernel, true
same-source upper law, identity multiplier and true original projected mark.
The gain is only totalized off its closed lower-plus-upper legal window.
No energy, regularity of fourth moments, or numerical price is assumed. -/
theorem actual (ρ:Measure (X×K))[IsProbabilityMeasure ρ](p:X×K→ℝ)
    (hρ:ρ=densityLaw ((volume:Measure X).prod (volume:Measure K)) p)
    (hp:ContDiff ℝ ω p)(hp0:∀z,0<p z)(hT:TameRatio p 1)(hpR:Relative p p)
    (J:X→ℝ)(hJ:ContDiff ℝ 2 J)(F:X×K→X)(hF:ContDiff ℝ ∞ F)
    (hFR:Relative (fun z=>p z • F z) p)(iF:MemLp F 2 ρ)(C:X×K→L[ℝ]X)
    {χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2):
    let τ:=VisitPositiveNormalizedFibre.fibre (volume:Measure K) (ENNReal.ofReal ∘ p)
    let κ:=((Kernel.id (α:=X)).prod τ).map C
    let ν:=ρ.fst
    let g:=scaledGain χ h
    let g₀:=VisitTerminalWindowTotalize.gain g a v
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    let T:=fun q=>(chart C (g q)).symm
    let m:=fun q (z:S)=>∫k:K,pairDensity p (T q (z,k))
    let n:=fun q (z:S)=>∫k:K,pairDensity p (T q (z,k)) • F (T q (z,k)).1
    let φ:=fun q (z:S)=>(m q z)⁻¹ • n q z
    let A:=fun x=>J x+log (∫k:K,p (x,k))
    let L:=fun q (z:S)=>log (m q z)+J z.1+‖z.2‖^2/2+
      log (ColdStartV13.HeatEquation.prefactor X (1-(g q)^2)/(ColdStartV13.HeatEquation.prefactor X 1)^2)
    ∃D:Frame I I,D.ν=ν ∧ D.κ=κ ∧ D.J=J ∧ D.A=A ∧
      D.gain=g₀ ∧ D.N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
      D.ψ=φ v ∧ D.φ=(φ ∘ clip a v) ∧
      (∀q,(ρ.prod Γ).map (H q)=ν ⊗ₘ readKernel κ (g q)) ∧
      D.μ=(ρ.prod Γ).map (H v) ∧
      (∀x,D.Hi x=retainedLaw (D.κ x) (D.gain v)) ∧
      VisitGeneralGainMatrix.Chart D.gain D.speed a v (1/8) (1/2) ∧
      VisitGeneralActualEasyRead.ProjectedMark D.ν D.Hi a (time D.gain v) D.ψ D.φ ∧
      Measurable D.A ∧ D.ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (D.A x-D.J x))) ∧
      Measurable (Function.uncurry D.φ) ∧
      (∀q,ContDiff ℝ ∞ (D.φ q)) ∧
      (∀q,D.lo v q=L (clip a v q)) ∧ Function.uncurry (D.upper v)=L v:=by
  intro τ κ ν g g₀ H T m n φ A L
  classical
  have hav:a≤v:=by linarith [hv.1]
  have hvc:v∈Icc a v:=⟨hav,le_rfl⟩
  have gainV:g₀ v=g v:=same_gain g hvc
  have timeEq(q:ℝ)(hq:q∈Icc a v):time g₀ v q=time g v q:=same_time g hq
  have sub:Icc a (a+1)⊆Icc a v:=fun q hq=>⟨hq.1,hq.2.trans (by linarith [hv.1])⟩
  have W:=VisitTerminalLiveGainChart.live hχ hχ' hh hh' ha hv hvp
  have W₀:=VisitTerminalWindowTotalize.chart W
  obtain ⟨kτ,kκ,_dLaw,hν,_hτ,_hκ,hPush,hLog,_hm,_hC,_hnp,_hmp,_hlp,hφ,iφ,hProj⟩:=
    VisitTerminalNativeWindowPinned.actual ρ p hρ hp hp0 hT hpR J F hF hFR iF C hχ hχ' hh hh' ha hv hvp
  let _:IsMarkovKernel κ:=kκ
  let Hi:=readKernel κ (g v)
  let D:Frame I I:={
    ν:=ν, κ:=κ, Hi:=Hi, prob:=inferInstance, priorMark:=kκ, highMark:=inferInstance,
    J:=J,A:=A,J2:=hJ,N:=fun _=>ContinuousLinearMap.id ℝ X,
    ψ:=φ v,φ:=φ ∘ clip a v,gain:=g₀,speed:=VisitTerminalLiveGainChart.speed }
  have high(x:X):D.Hi x=retainedLaw (D.κ x) (D.gain v):=by
    change Hi x=retainedLaw (κ x) (g₀ v)
    rw [gainV]
    exact readKernel_apply κ (g v) x
  have hpW(x:X):0<∫k:K,p (x,k):=(VisitTerminalFixedSideKernel.slice p hT x).2
  have ma:Measurable A:=hJ.continuous.measurable.add
    (measurable_log.comp hp.continuous.stronglyMeasurable.integral_prod_right'.measurable)
  have lawA:D.ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (D.A x-D.J x))):=by
    change ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (A x-J x)))
    have hN:ν=densityLaw volume (fun x=>∫k:K,p (x,k)):=hν
    rw [hN]
    unfold densityLaw
    congr 1
    funext x
    dsimp only [A]
    rw [show J x+log (∫k:K,p (x,k))-J x=log (∫k:K,p (x,k)) by ring,exp_log (hpW x)]
  have proj:VisitGeneralActualEasyRead.ProjectedMark D.ν D.Hi a (time D.gain v) D.ψ D.φ:=by
    refine ⟨(hφ v hvc).continuous.stronglyMeasurable,iφ,?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      refine ae_of_all _ (fun x=>?_ )
      change Continuous (fun o:X=>φ (clip a v q) (x,o))
      rw [clip_eq (sub hq)]
      exact (hφ q (sub hq)).continuous.comp (continuous_const.prodMk continuous_id)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      simpa only [D,Function.comp_apply,clip_eq (sub hq),timeEq q (sub hq)] using hProj q hq
  have wm:Measurable (Function.uncurry D.φ):=
    (VisitTerminalWindowFieldMeasurable.actual p hp.continuous F hF.continuous C g₀ W₀.measurable).2.2
  have low(q:ℝ):D.lo v q=L (clip a v q):=by
    unfold Frame.lo
    change Function.uncurry (relativeJointLog κ A (exp (-time g₀ v q)*g₀ v))=_
    have e:exp (-time g₀ v q)*g₀ v=g (clip a v q):=all_time W q
    rw [e]
    funext z
    exact hLog _ (clip_mem hav q) z
  have up:Function.uncurry (D.upper v)=L v:=by
    change Function.uncurry (relativeJointLog κ A (g₀ v))=_
    rw [gainV]
    funext z
    exact hLog _ hvc z
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hPush,(hPush v).symm,high,
    W₀,proj,ma,lawA,wm,(fun q=>hφ _ (clip_mem hav q)),low,up⟩
end
end ColdStartV13.VisitTerminalWindowFixedFrame
#print axioms ColdStartV13.VisitTerminalWindowFixedFrame.actual
