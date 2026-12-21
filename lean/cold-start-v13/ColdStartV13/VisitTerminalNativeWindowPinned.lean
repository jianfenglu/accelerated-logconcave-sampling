import ColdStartV13.VisitTerminalNativeWindowFields
namespace ColdStartV13.VisitTerminalNativeWindowPinned
open Set Real Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw
open ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.VisitTerminalObservedImpulseEnvelope ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.RelativeDeBruijn
open ColdStartV13.OUGradientBudget (observedPair)
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
set_option maxHeartbeats 1200000
variable {I K M:Type*}[Fintype I][NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K]
 [MeasurableSpace K][BorelSpace K][NormedAddCommGroup M][InnerProductSpace ℝ M][FiniteDimensional ℝ M]
 [CompleteSpace M]
local notation "X" => ColdStartV13.GaussianSobolev.V I
local notation "Γ" => stdGaussian X

/-- Simultaneous true low likelihood and same-bank projected signed mark.
This pins the two analytic fields to the true retained high/low law before
any weight, precision averaging, or numerical price is introduced. -/
theorem actual
    (ρ:Measure (X×K))[IsProbabilityMeasure ρ](p:X×K→ℝ)
    (hρ:ρ=densityLaw ((volume:Measure X).prod (volume:Measure K)) p)
    (hp:ContDiff ℝ ω p)(hp0:∀x,0<p x)(hT:TameRatio p 1)(hpR:Relative p p)
    (J:X→ℝ)(F:X×K→M)(hF:ContDiff ℝ ∞ F)(hFR:Relative (fun z=>p z • F z) p)
    (iF:MemLp F 2 ρ)(C:X×K→L[ℝ]X)
    {χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hvp:h*(v+2)≤3/2):
    let τ:=VisitPositiveNormalizedFibre.fibre (volume:Measure K) (ENNReal.ofReal ∘ p)
    let κ:=((Kernel.id (α:=X)).prod τ).map C
    let ν:=ρ.fst
    let g:=scaledGain χ h
    let Hi:=readKernel κ (g v)
    let S:=fun q=>(chart C (g q)).symm
    let f:=fun q z=>∫k:K,pairDensity p (S q (z,k))
    let n:=fun q z=>∫k:K,pairDensity p (S q (z,k)) • F (S q (z,k)).1
    let φ:=fun q z=>(f q z)⁻¹ • n q z
    let A:=fun x=>J x+log (∫k:K,p (x,k))
    let Ω:=ν ⊗ₘ Hi.prod (Kernel.const X Γ)
    let R:=fun q (z:X×(X×X))=>(z.1,observedPair (time g v q) z.2)
    let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
    IsMarkovKernel τ ∧ IsMarkovKernel κ ∧
    ρ=ν ⊗ₘ τ ∧ ν=densityLaw volume (fun x=>∫k:K,p (x,k)) ∧
    (∀x,τ x=densityLaw volume (fun k:K=>p (x,k)/(∫u:K,p (x,u)))) ∧
    (∀x,κ x=(τ x).map (fun k=>C (x,k))) ∧
    (∀q,(ρ.prod Γ).map (H q)=ν ⊗ₘ readKernel κ (g q)) ∧
    (∀q∈Icc a v,∀z : X×X,relativeJointLog κ A (g q) z.1 z.2=
      log (f q z)+J z.1+‖z.2‖^2/2+log (ColdStartV13.HeatEquation.prefactor X (1-(g q)^2)/
        (ColdStartV13.HeatEquation.prefactor X 1)^2)) ∧
    (∀q∈Icc a v,∀z,0<f q z) ∧
    (∀q∈Icc a v,ContDiff ℝ ∞ (f q) ∧ ContDiff ℝ ∞ (n q)) ∧
    (∀j:ℕ,∃B≥0,∃d:ℕ,∀q∈Icc a v,∀z,‖iteratedFDeriv ℝ j (n q) z‖≤B*(1+‖z‖)^d*f q z) ∧
    (∀j:ℕ,∃B≥0,∃d:ℕ,∀q∈Icc a v,∀z,‖iteratedFDeriv ℝ j (f q) z‖≤B*(1+‖z‖)^d*f q z) ∧
    (∀j:ℕ,∃B≥0,∃d:ℕ,∀q∈Icc a v,∀z,‖iteratedFDeriv ℝ (j+1) (log ∘ f q) z‖≤B*(1+‖z‖)^d) ∧
    (∀q∈Icc a v,ContDiff ℝ ∞ (φ q)) ∧
    MemLp (φ v) 2 (ν ⊗ₘ Hi) ∧
    ∀q∈Icc a (a+1),Ω[(fun z=>φ v (z.1,z.2.1))|MeasurableSpace.comap (R q) inferInstance]=ᵐ[Ω]
      (fun z=>φ q (R q z)):=by
  classical
  dsimp only
  let e:=ENNReal.ofReal ∘ p
  let τ:=VisitPositiveNormalizedFibre.fibre (volume:Measure K) e
  let κ:=((Kernel.id (α:=X)).prod τ).map C
  let g:=scaledGain χ h
  have hav:a≤v:=by linarith [hv.1]
  have wv:v∈Icc a v:=⟨hav,le_rfl⟩
  let wg:=VisitTerminalLiveGainChart.live hχ hχ' hh hh' ha hv hvp
  have hs(q:ℝ)(hq:q∈Icc a v):(g q)^2<1:=by linarith [(wg.bounds hq).1]
  have he(q:ℝ)(hq:q∈Icc a v):safeStd (g q)=√(1-(g q)^2):=by simp [safeStd,hs q hq]
  obtain ⟨markτ,markκ,hLaw,hMarg,hPrior⟩:=VisitTerminalActualSidePrior.actual ρ p hρ hT C
  let _:IsMarkovKernel τ:=markτ
  let _:IsMarkovKernel κ:=markκ
  let ν:=ρ.fst
  let Hi:=readKernel κ (g v)
  let S:=fun q=>(chart C (g q)).symm
  let m:=fun q z=>∫k:K,pairDensity p (S q (z,k))
  let n:=fun q z=>∫k:K,pairDensity p (S q (z,k)) • F (S q (z,k)).1
  let φ:=fun q z=>(m q z)⁻¹ • n q z
  let A:=fun x=>J x+log (∫k:K,p (x,k))
  let P:=pairDensity (E:=X) p
  let Q:=fun z:(X×K)×X=>stdDensity z.2 • (p z.1 • F z.1)
  obtain ⟨hP,hQ,hPR,hQR⟩:=VisitTerminalRawSignedGaussianProduct.actual (G:=X) p hp hp0 hpR
    (fun z=>p z • F z) ((hp.of_le (by simp)).smul hF) hFR
  obtain ⟨hm,hC,hNprice,hMprice,hLogPrice⟩:=VisitTerminalCompactRetainedJets.actual C hχ hχ' hh hh' ha hav hvp P
    (VisitTerminalObservedImpulseEnvelope.gaussian p hT) (hP.of_le (by simp)) hPR Q hQ hQR
  have eqN(q:ℝ):(fun z:X×X=>∫k:K,Q (S q (z,k)))=n q:=by
    funext z
    apply integral_congr_ae
    exact ae_of_all _ fun k=>by simp [Q,pairDensity,smul_smul,mul_comm]
  have hn(q:ℝ)(hq:q∈Icc a v):ContDiff ℝ ∞ (n q):=by
    have hN :=(hC q hq).2
    change ContDiff ℝ ∞ (fun z:X×X=>∫k:K,Q (S q (z,k))) at hN
    rwa [eqN q] at hN
  have hφ(q:ℝ)(hq:q∈Icc a v):ContDiff ℝ ∞ (φ q):=
    (((hC q hq).1).inv fun z=>(hm q hq z).ne').smul (hn q hq)
  have hpN(j:ℕ):∃B≥0,∃d:ℕ,∀q∈Icc a v,∀z,‖iteratedFDeriv ℝ j (n q) z‖≤B*(1+‖z‖)^d*m q z:=by
    obtain ⟨B,hB,d,hD⟩:=hNprice j
    refine ⟨B,hB,d,?_⟩
    intro q hq z
    have hp:=hD q hq z
    change ‖iteratedFDeriv ℝ j (fun x:X×X=>∫k:K,Q (S q (x,k))) z‖≤B*(1+‖z‖)^d*m q z at hp
    rwa [eqN q] at hp
  have hκPoint(x:X):κ x=(densityLaw volume (fun k:K=>p (x,k)/(∫u:K,p (x,u)))).map (fun k=>C (x,k)):=hPrior x
  have hLog(q:ℝ)(hq:q∈Icc a v)(z:X×X): relativeJointLog κ A (g q) z.1 z.2=
      log (m q z)+J z.1+‖z.2‖^2/2+log (ColdStartV13.HeatEquation.prefactor X (1-(g q)^2)/
      (ColdStartV13.HeatEquation.prefactor X 1)^2):=by
    have E:=VisitTerminalWindowLogMatch.actual p hp.continuous hp0
      (fun x=>(VisitTerminalFixedSideKernel.slice p hT x).1) J C κ hκPoint (hs q hq) z.1 z.2
    simpa only [m,S,chart,he q hq] using E
  let μ:=ρ.prod Γ
  let H:=fun q (z:(X×K)×X)=>(z.1.1,g q • C z.1+√(1-(g q)^2) • z.2)
  have hiF:Integrable F ρ:=iF.integrable (by norm_num)
  have hBay(q:ℝ)(hq:q∈Icc a v):
      μ[(fun z=>F z.1)|MeasurableSpace.comap (H q) inferInstance]=ᵐ[μ] (fun z=>φ q (H q z)):=by
    let m₀:Measure (X×K):=(volume:Measure X).prod (volume:Measure K)
    let m₁:Measure (X×X):=(volume:Measure X).prod (volume:Measure X)
    choose d B hB hJ using (show ∀k,∃d:ℕ,∃B≥0,∀x,‖iteratedFDeriv ℝ k p x‖≤B*(1+‖x‖)^d*p x from by
      intro k;obtain ⟨B,hB,d,hJ⟩:=hpR k;exact ⟨d,B,hB,hJ⟩)
    have P:=VisitTerminalObservedExplicitMark.conditional ρ m₀ m₁ p hρ hp hp0 hT d
      (fun k=>⟨B k,hB k,hJ k⟩) F hF hiF (g q • C) (safePos (g q))
    simpa only [μ,H,φ,m,n,S,chart,he q hq,smul_apply] using P
  have hτ(x:X):τ x=densityLaw volume (fun k:K=>p (x,k)/(∫u:K,p (x,u))):=by
    let m₀:=∫u:K,p (x,u)
    have hm₀:0<m₀:=(VisitTerminalFixedSideKernel.slice p hT x).2
    have he:Measurable e:=hp.continuous.measurable.ennreal_ofReal
    have em:VisitPositiveNormalizedFibre.mass volume e x=ENNReal.ofReal m₀:=
      (ofReal_integral_eq_lintegral_ofReal (VisitTerminalFixedSideKernel.slice p hT x).1
        (ae_of_all _ (fun k=>(hp0 (x,k)).le))).symm
    rw [show τ x=_ from VisitPositiveNormalizedFibre.fibre_apply _ e he x,em]
    unfold densityLaw
    congr 1
    funext k
    change (ENNReal.ofReal m₀)⁻¹*ENNReal.ofReal (p (x,k))=ENNReal.ofReal (p (x,k)/m₀)
    rw [←ENNReal.ofReal_inv_of_pos hm₀,←ENNReal.ofReal_mul (inv_nonneg.mpr hm₀.le),div_eq_mul_inv,mul_comm]
  have hProj(q:ℝ)(hq:q∈Icc a (a+1)):=VisitTerminalPhysicalClockConditional.actual ρ ν τ hLaw κ C C.continuous.measurable
    (fun x=>by rw [hτ x];exact hκPoint x) F hF.continuous.stronglyMeasurable iF hχ hχ' hh hh' ha hv hvp hq
    (φ v) (φ q) ((hφ v wv).continuous.stronglyMeasurable) ((hφ q ⟨hq.1,hq.2.trans (by linarith [hv.1])⟩).continuous.stronglyMeasurable)
    (hBay v wv) (hBay q ⟨hq.1,hq.2.trans (by linarith [hv.1])⟩)
  obtain ⟨hL, _⟩:=hProj a ⟨le_rfl,by linarith⟩
  have hτκ(x:X):κ x=(τ x).map (fun k=>C (x,k)):=by rw [hτ x];exact hκPoint x
  have hPush(q:ℝ):(ρ.prod Γ).map (H q)=ν ⊗ₘ readKernel κ (g q):=
    VisitTerminalPhysicalFixedSideReadLaw.actual ρ ν τ hLaw κ C C.continuous.measurable hτκ (g q)
  exact ⟨markτ,markκ,hLaw,hMarg,hτ,hτκ,hPush,hLog,hm,
    fun q hq=>⟨(hC q hq).1,hn q hq⟩,hpN,hMprice,hLogPrice,hφ,hL,fun q hq=>(hProj q hq).2⟩
end
end ColdStartV13.VisitTerminalNativeWindowPinned
#print axioms ColdStartV13.VisitTerminalNativeWindowPinned.actual
