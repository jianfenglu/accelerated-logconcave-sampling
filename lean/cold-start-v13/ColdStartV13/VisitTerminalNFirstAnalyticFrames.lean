import ColdStartV13.VisitTerminalNativeNDisintegrate
import ColdStartV13.VisitTerminalOriginalNHigh
import ColdStartV13.VisitTerminalNativeWindowFamily
namespace ColdStartV13.VisitTerminalNFirstAnalyticFrames
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalFixedNPhysicalRead ColdStartV13.VisitTerminalOriginalSideOrder
open ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalSignedNativeNumerator (Relative)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ProbabilityTheory MeasureTheory ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual analytic frames on the original full simultaneous tree and
original N strata. Each upper law is the literal original physical read,
and the unconditioned law still uses the original single side measure. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ]
    (η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    {h a v:ℝ}(hh:0≤h)(hh₁:h≤1/10)(ha:10≤a)(hv:v∈Icc (a+2) (a+3))(hv':h*(v+2)≤3/2):
    let X:=Space d
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let K:=Space (rank d n)
    let A:=(bc m d).trans (physical n hn)
    let τ:=μ.prod (stdGaussian X)
    let χ:=(rho η)⁻¹^2
    let e:=act η
    let l:=ldir η
    let Q:=fun p (z:Z m d×X)=>
      (slot n z.1,(z.1.1.1,VisitTerminalMarkedBayes.center (gain p) h (pair e l z.1)+
        sqrt (var (gain p) χ p h) • z.2))
    let C:=fixedRead n e l hn χ h
    let H:=fun p (z:(X×K)×X)=>(z.1.1,scaledGain χ h p • C z.1+sqrt (1-(scaledGain χ h p)^2) • z.2)
    ∀(g:(X×X)×K→ℝ)(_ : ContDiff ℝ ω g)(_ : TameRatio g 1)(_ : Relative g g)(_ : ∀z,0<g z),
      τ.map A=densityLaw (((volume:Measure X).prod volume).prod volume) g →
      ∀(F:(X×X)×K→X),ContDiff ℝ ∞ F → Relative (fun z=>g z • F z) g →
      ∀(J:X→ℝ),ContDiff ℝ 4 J → C1Poly J → C1Poly (fderiv ℝ J) →
      (∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z) → Integrable (fun x=>exp (-J x)) volume →
      let g₀:=g ∘ (order.symm:X×(X×K)→(X×X)×K)
      let F₀:=F ∘ (order.symm:X×(X×K)→(X×X)×K)
      let pN:=fun x z=>g₀ (x,z)/(∫u:X×K,g₀ (x,u) ∂((volume:Measure X).prod (volume:Measure K)))
      let u:=scaledGain χ h
      let I:=fun p=>(VisitTerminalActualCompactGain.chart C (u p)).symm
      let Z:=fun x p (z:X×X)=>∫k:K,VisitComplementDensity.pairDensity (pN x) (I p (z,k))
      let φ:=fun x p (z:X×X)=>(Z x p z)⁻¹ •
        (∫k:K,VisitComplementDensity.pairDensity (pN x) (I p (z,k)) • F₀ (x,(I p (z,k)).1))
      let L:=fun x p (z:X×X)=>log (Z x p z)+J z.1+‖z.2‖^2/2+
        log (HeatEquation.prefactor X (1-(u p)^2)/(HeatEquation.prefactor X 1)^2)
      ∃(P:Measure X)(ρ:Kernel X (X×K))(D:X→Frame (Fin d) (Fin d)),
        IsProbabilityMeasure P ∧ IsMarkovKernel ρ ∧
        P=(τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A)).fst ∧
        (τ.map ((order:((X×X)×K)→X×(X×K)) ∘ A))=P ⊗ₘ ρ ∧
        (∀x,Regular (D x) a v (1/8) (1/2) ∧ (D x).μ=((ρ.prod (Kernel.const X (stdGaussian X))).map (H v)) x ∧
          (D x).J=J ∧ (D x).gain=VisitTerminalWindowTotalize.gain u a v ∧
          (D x).N=(fun _=>ContinuousLinearMap.id ℝ X) ∧
          (D x).ψ=φ x v ∧ (D x).φ=φ x ∘ VisitTerminalWindowTotalize.clip a v ∧
          (∀q,(D x).lo v q=L x (VisitTerminalWindowTotalize.clip a v q)) ∧
          Function.uncurry ((D x).upper v)=L x v ∧
          (∀p∈Icc a v,(∀z,0<Z x p z) ∧ ContDiff ℝ 4 (L x p) ∧ ContDiff ℝ ∞ (φ x p))) ∧
        ∀p∈Icc a v,(τ.prod (stdGaussian X)).map (Q p)=P ⊗ₘ ((ρ.prod (Kernel.const X (stdGaussian X))).map (H p)):=by
  intro X n hn K A τ χ e l Q C H g hg ht hR hg₀ hA F hF hFR J hJ pJ pDJ jPSD jInt g₀ F₀ pN u I Z φ L
  let T:=((order:((X×X)×K)→X×(X×K)) ∘ A)
  let μ₀:=τ.map T
  have mT:Measurable T:=order.continuous.measurable.comp A.continuous.measurable
  let :IsProbabilityMeasure μ₀:=(Measure.isProbabilityMeasure_map_iff mT.aemeasurable).2 inferInstance
  obtain ⟨hμ,gg,gt,gR,gF,gpos₀⟩:=VisitTerminalOriginalSideOrder.actual (τ.map A) g hA hg ht hg₀ hR
    (fun z=>g z • F z) ((hg.of_le (by simp)).smul hF) hFR
  have p₀:μ₀=densityLaw ((volume:Measure X).prod ((volume:Measure X).prod (volume:Measure K))) g₀:=by
    dsimp only [μ₀,T]
    rw [←Measure.map_map order.continuous.measurable A.continuous.measurable]
    exact hμ
  have hF₀:ContDiff ℝ ∞ F₀:=hF.comp (order : ((X×X)×K) ≃L[ℝ] X×(X×K)).symm.contDiff
  obtain ⟨mark,law,hP,fibre,reg,mom⟩:=VisitTerminalPhysicalSideDisintegration.actual μ₀ g₀ gg gt gR F₀ hF₀ gF p₀
  let P:=μ₀.fst
  let W:=fun x:X=>∫z:X×K,g₀ (x,z) ∂((volume:Measure X).prod (volume:Measure K))
  let p:=fun x z=>g₀ (x,z)/W x
  let ρ:=VisitPositiveNormalizedFibre.fibre ((volume:Measure X).prod (volume:Measure K)) (ENNReal.ofReal ∘ g₀)
  let _:IsMarkovKernel ρ:=mark
  let _:IsProbabilityMeasure P:=inferInstance
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  obtain ⟨highMark,D,hD⟩:=VisitTerminalNativeWindowFamily.actual ρ p (fun x z=>F₀ (x,z)) fibre
    (fun x=>(reg x).1) (fun x=>(reg x).2.2.2.1)
    (fun x=>(reg x).2.1) (fun x=>(reg x).2.2.1)
    (fun x=>(reg x).2.2.2.2.1) (fun x=>(reg x).2.2.2.2.2) mom
    J hJ pJ pDJ jPSD jInt C hχ hχ' hh hh₁ ha hv hv'
  refine ⟨P,ρ,D,inferInstance,mark,rfl,law,?_,?_⟩
  · intro x
    obtain ⟨hr,hμ,hJ',hg',hId,hψ,hφ,hL,hU,hC,_⟩:=hD x
    exact ⟨hr,hμ,hJ',hg',hId,hψ,hφ,hL,hU,hC⟩
  · intro p' hp'
    have hw:h*(p'+2)≤3/2:=(mul_le_mul_of_nonneg_left (by linarith [hp'.2]) hh).trans hv'
    exact VisitTerminalOriginalNHigh.actual μ η i hη hh hh₁ (ha.trans hp'.1) hw P ρ law
end
end ColdStartV13.VisitTerminalNFirstAnalyticFrames
#print axioms ColdStartV13.VisitTerminalNFirstAnalyticFrames.actual
