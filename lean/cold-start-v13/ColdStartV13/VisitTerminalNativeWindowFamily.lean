import ColdStartV13.VisitTerminalOriginalWindowRegular
namespace ColdStartV13.VisitTerminalNativeWindowFamily
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitTerminalActualCompactGain (chart)
open ColdStartV13.VisitTerminalWindowTotalize (clip same_gain)
open ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw (readKernel readKernel_apply)
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitScaledPrecisionGain (scaledGain)
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitRetainedOUProjection (retainedLower)
open ColdStartV13.VisitRetainedKernelLaw
open ColdStartV13.VisitGeneralGainObservation (observed)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1450000
variable {Θ I K:Type*}[MeasurableSpace Θ][Fintype I][DecidableEq I]
  [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "S" => X×X
local notation "Γ" => stdGaussian X

/-- Use one actual canonical frame at every original N value, with exact
high and low kernels for the same physical bank. Constants for Regular can
depend on N; no quantitative fourth or sidewise bound is part of this family. -/
theorem actual (ρ:Kernel Θ (X×K))[IsMarkovKernel ρ](p:Θ→(X×K)→ℝ)(F:Θ→(X×K)→X)
    (hρ:∀θ,ρ θ=densityLaw ((volume:Measure X).prod (volume:Measure K)) (p θ))
    (hp:∀θ,ContDiff ℝ ω (p θ))(hp0:∀θ z,0<p θ z)(hT:∀θ,TameRatio (p θ) 1)
    (hr:∀θ,Relative (p θ) (p θ))(hF:∀θ,ContDiff ℝ ∞ (F θ))
    (hf:∀θ,Relative (fun x=>p θ x • F θ x) (p θ))(iF:∀θ,MemLp (F θ) 2 (ρ θ))
    (J:X→ℝ)(hJ:ContDiff ℝ 4 J)(pJ:C1Poly J)(pDJ:C1Poly (fderiv ℝ J))
    (jPSD:∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)(jInt:Integrable (fun x=>exp (-J x)) volume)
    (C:X×K→L[ℝ]X){χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2):
    let g:=scaledGain χ h
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    let high:=fun q=>(ρ.prod (Kernel.const Θ Γ)).map (H q)
    let T:=fun q=>(chart C (g q)).symm
    let m:=fun θ q (z:S)=>∫k:K,pairDensity (p θ) (T q (z,k))
    let n:=fun θ q (z:S)=>∫k:K,pairDensity (p θ) (T q (z,k)) • F θ (T q (z,k)).1
    let φ:=fun θ q (z:S)=>(m θ q z)⁻¹ • n θ q z
    let L:=fun θ q (z:S)=>log (m θ q z)+J z.1+‖z.2‖^2/2+
      log (ColdStartV13.HeatEquation.prefactor X (1-(g q)^2)/(ColdStartV13.HeatEquation.prefactor X 1)^2)
    (∀q,IsMarkovKernel (high q)) ∧
    ∃D:Θ→Frame I I,
      ∀θ,Regular (D θ) a v (1/8) (1/2) ∧ (D θ).μ=high v θ ∧
      (D θ).J=J ∧ (D θ).gain=VisitTerminalWindowTotalize.gain g a v ∧
      (D θ).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
      (D θ).ψ=φ θ v ∧ (D θ).φ=φ θ ∘ clip a v ∧
      (∀q,(D θ).lo v q=L θ (clip a v q)) ∧ Function.uncurry ((D θ).upper v)=L θ v ∧
      (∀q∈Icc a v,(∀z,0<m θ q z) ∧ ContDiff ℝ 4 (L θ q) ∧ ContDiff ℝ ∞ (φ θ q)) ∧
      ∀q∈Icc a (a+1),retainedLower (D θ).μ (time (D θ).gain v q)=high q θ:=by
  intro g H high T m n φ L
  classical
  have mH(q:ℝ):Measurable (H q):=by dsimp [H];fun_prop
  have hM(q:ℝ):IsMarkovKernel (high q):=Kernel.IsMarkovKernel.map _ (mH q)
  have hA(q:ℝ)(θ:Θ):high q θ=((ρ θ).prod Γ).map (H q):=by
    change ((ρ.prod (Kernel.const Θ Γ)).map (H q)) θ=_
    rw [Kernel.map_apply _ (mH q),Kernel.prod_apply,Kernel.const_apply]
  have hav:a≤v:=by linarith [hv.1]
  have hvc:v∈Icc a v:=⟨hav,le_rfl⟩
  have sub:Icc a (a+1)⊆Icc a v:=fun q hq=>⟨hq.1,hq.2.trans (by linarith [hv.1])⟩
  have WG:=VisitTerminalLiveGainChart.live hχ hχ' hh hh' ha hv hvp
  refine ⟨hM,?_⟩
  have one(θ:Θ):∃D:Frame I I,Regular D a v (1/8) (1/2) ∧ D.μ=high v θ ∧
      D.J=J ∧ D.gain=VisitTerminalWindowTotalize.gain g a v ∧
      D.N=(fun _=>ContinuousLinearMap.id ℝ X) ∧ D.ψ=φ θ v ∧ D.φ=φ θ ∘ clip a v ∧
      (∀q,D.lo v q=L θ (clip a v q)) ∧ Function.uncurry (D.upper v)=L θ v ∧
      (∀q∈Icc a v,(∀z,0<m θ q z) ∧ ContDiff ℝ 4 (L θ q) ∧ ContDiff ℝ ∞ (φ θ q)) ∧
      ∀q∈Icc a (a+1),retainedLower D.μ (time D.gain v q)=high q θ:=by
    obtain ⟨D,r,hν,hκ,hDJ,rg,rN,hψ,hφ,hPush,hHi,hDA,hLo,hUp⟩:=
      VisitTerminalOriginalWindowRegular.actual (ρ θ) (p θ) (hρ θ) (hp θ) (hp0 θ) (hT θ) (hr θ)
        J hJ pJ pDJ jPSD jInt (F θ) (hF θ) (hf θ) (iF θ) C hχ hχ' hh hh' ha hv hvp
    have analytic(q:ℝ)(hq:q∈Icc a v):
        (∀z,0<m θ q z) ∧ ContDiff ℝ 4 (L θ q) ∧ ContDiff ℝ ∞ (φ θ q):=by
      obtain ⟨_,_,_,_,_,_,_,_,hpos,hSmooth,_,_,_,φSmooth,_,_⟩:=
        VisitTerminalNativeWindowPinned.actual (ρ θ) (p θ) (hρ θ) (hp θ) (hp0 θ) (hT θ) (hr θ)
          J (F θ) (hF θ) (hf θ) (iF θ) C hχ hχ' hh hh' ha hv hvp
      refine ⟨hpos q hq,?_,φSmooth q hq⟩
      have mC:ContDiff ℝ 4 (m θ q):=((hSmooth q hq).1).of_le (by simp)
      have jC:ContDiff ℝ 4 (J ∘ Prod.fst : S→ℝ):=hJ.comp contDiff_fst
      have oC:ContDiff ℝ 4 (fun z:S=>‖z.2‖^2/2):=((contDiff_snd.norm_sq ℝ)).div_const 2
      exact (((mC.log (fun z=>(hpos q hq z).ne')).add jC).add oC).add contDiff_const
    refine ⟨D,r,hHi.trans (hA v θ).symm,hDJ,rg,rN,hψ,hφ,hLo,hUp,analytic,?_⟩
    intro q hq
    have hg(q₀:ℝ)(hq₀:q₀∈Icc a v):D.gain q₀=g q₀:=congrFun rg q₀ |>.trans (same_gain g hq₀)
    have hβ:D.gain v≤1:=by
      rw [hg v hvc]
      nlinarith only [(WG.bounds hvc).1,sq_nonneg (g v-1)]
    change retainedLower (D.ν ⊗ₘ D.Hi) (time D.gain v q) = high q θ
    rw [retained_lower_measure_disintegration,hA]
    have hK:lowerMomentumKernel D.Hi (time D.gain v q)=readKernel D.κ (g q):=by
      ext1 y
      rw [lowerMomentumKernel_apply,readKernel_apply,r.high,←hg q (sub hq)]
      exact observed (D.κ y) r.chart.toWindow hq hβ
    rw [hK,hν,hκ]
    exact (hPush q).symm
  choose D hD using one
  exact ⟨D,hD⟩
end
end ColdStartV13.VisitTerminalNativeWindowFamily
#print axioms ColdStartV13.VisitTerminalNativeWindowFamily.actual
