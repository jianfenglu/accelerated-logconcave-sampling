import ColdStartV13.VisitTerminalFixedNLowerMoments
import ColdStartV13.VisitTerminalSameLawCovarianceDerivative
namespace ColdStartV13.VisitTerminalNativeLowerSignedFibre
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitTerminalLiteralMixedTrace (dx)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPaidPhysical (curr slope)
open ColdStartV13.VisitTerminalPaidField (All one prod observation)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory Gradient
noncomputable section
set_option maxHeartbeats 1650000
variable {I K:Type*}[Fintype I]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
local notation "X" => V I
local notation "B" => (std (I:=I))

/-- The exact signed h derivative at a true original (Y,N) fibre,
substituting the real current covariance and the matching canonical velocity
into the two native signed mixed arrays, before any absolute value. -/
theorem actual (g:(X×X)×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (RW RD:(X×K)→L[ℝ]X)(N y:X)(J:X→ℝ)(hJ:Differentiable ℝ J)(C:X×K→L[ℝ]X)
    {s β χ p h m:ℝ}(hm:0<m)(hb:β≠0)(hv:0<var β χ p h)
    (hs:(safeStd s)^2=var β χ p h)(hc:∀y' k,s • C (y',k)=β • (RW (N,k)+h • RD (N,k)))
    (offset:ℝ)(D:Frame I I)(upper:ℝ)(hId:D.N=(fun _=>ContinuousLinearMap.id ℝ X)):
    let gN:=fun z:X×K=>g ((z.1,N),z.2)/m
    let R:=fun k:K=>(RW (N,k),RD (N,k))
    let μ:=fun x:X=>densityLaw (volume:Measure K) (fun k=>gN (x,k)/(∫u:K,gN (x,u)))
    let T:=(chart C s).symm
    let den:=fun z:X×X=>∫k:K,pairDensity gN (T (z,k))
    let L:=fun z:X×X=>log (den z)+J z.1+‖z.2‖^2/2+offset
    let U:=fun i k=>fderiv ℝ (log ∘ gN) (y,k) (B i,0)+fderiv ℝ J y (B i)
    TameRatio gN j → (∀z,0<den z) → D.lo upper p=L → ContDiff ℝ 2 L →
    Differentiable ℝ (D.φ p) →
    (∀j z,curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ z.1) R (fun _=>1) (B j) z.2=
      β*⟪D.φ p z,B j⟫_ℝ) →
    let ν:=observation (μ y) R β χ p h
    β⁻¹*(∑i:I,∫o:X,deriv (fun t:ℝ=>mass (μ y) R (U i) β χ p t o*
      (⟪B i,o⟫_ℝ+normal (μ y) R β χ p t (B i) o)) h)=
      ∫o,⟪posScore (D.lo upper p) (y,o),D.φ p (y,o)⟫_ℝ+D.pay upper p (y,o) ∂ν:=by
  intro gN R μ T den L U hT hDen hL cL hφ eV ν
  let A:=fun q k=>fderiv ℝ (log ∘ gN) (y,k) (q,0)
  let V₀:=fun j (z:X×X)=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ z.1) R (fun _=>1) (B j) z.2
  let Q:=fun i j (o:X)=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ y) R (U i) (B j) o-
    post (μ y) R β χ p h o (U i)*V₀ j (y,o)
  have g0(z:X×K):0<gN z:=div_pos (hg _) hm
  obtain ⟨prob,mR,mA,iR,iX,iV,iAff⟩:=VisitTerminalFixedNLowerMoments.actual gN hT g0 RW RD N y J β χ p h
  let _:IsProbabilityMeasure (μ y):=prob
  have H:=VisitTerminalPhysicalWindowScores.actual gN hT g0 C R mR J hJ s β χ p h offset hv hs hc y
    prob hDen (cL.differentiable (by norm_num)) (fun q=>one (mA q).2.1)
  have eU(i:I)(o:X):post (μ y) R β χ p h o (U i)=⟪posScore (D.lo upper p) (y,o),B i⟫_ℝ:=by
    rw [hL]
    exact (H (B i) o).1
  have eW(i:I)(o:X):⟪B i,o⟫_ℝ+normal (μ y) R β χ p h (B i) o=
      ⟪momScore (D.lo upper p) (y,o),B i⟫_ℝ:=by
    rw [hL]
    exact (H (B i) o).2
  have mOld(q:X):Measurable (A q):=
    ((ContinuousLinearMap.apply ℝ ℝ (q,(0:K))).continuous.comp
      (((hT.1.log (fun z=>(g0 z).ne')).continuous_fderiv (by norm_num)).comp
        (continuous_const.prodMk continuous_id))).measurable
  have eC(i l:I)(o:X):Q i l o=β*⟪dx (D.φ p) (y,o) (B i),B l⟫_ℝ:=by
    have C₀(i l:I):HasDerivAt (fun t:ℝ=>V₀ l (y+t • B i,o)) (Q i l o) 0:=
      VisitTerminalOriginalVelocityCovariance.actual g ht hg RW RD N y o (B i) (B l) (fderiv ℝ J y (B i)) C
        hm hv hs hc hT prob (mOld (B i)) (iAff (B l) o).1 (one (mA (B i)).2.1)
        (one (iAff (B l) o).2) (one (prod (mA (B i)).2.1 (iAff (B l) o).2))
    exact (VisitTerminalSameLawCovarianceDerivative.coordinates (D.φ p) hφ (y,o) β V₀
      (fun i l=>Q i l o) eV C₀).1 i l
  have dL:ContDiff ℝ 2 (D.lo upper p):=hL.symm ▸ cL
  exact VisitTerminalNormalizedIntegratedSigned.actual D hId upper p dL hφ (μ y) R mR y hb hv U
    (fun i=>(mA (B i)).1) (fun i=>(mA (B i)).2.2.1) (fun i=>(mA (B i)).2.2.2)
    iR iX (fun l=>iV (B l)) eU eW (fun l o=>eV l (y,o)) eC
end
end ColdStartV13.VisitTerminalNativeLowerSignedFibre
#print axioms ColdStartV13.VisitTerminalNativeLowerSignedFibre.actual
