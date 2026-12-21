import ColdStartV13.V0903QuantitativeOriginalRootLengths
import ColdStartV13.V0903QuantitativeTimeOriginalBill
import ColdStartV13.V0903OriginalOutputIntegral
import ColdStartV13.V0106SeedPrior
import ColdStartV13.KineticCanonicalFisherHistoryCore
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.V0903QuantitativeRealFourBill
import ColdStartV13.V0903QuantitativeNativeBudgetAmount
import ColdStartV13.V0903QuantitativePricePolynomial
import ColdStartV13.V0903QuantitativeRefreshActual

/-! The signed terminal projection for the original positive history. Its
physical array and Haar density are fixed by the same old phase; its next
pair is the actual canonical signed observable after OU refresh. In
particular the arbitrary mode remains unchanged. -/
namespace ColdStartV13.V0903QuantitativeOriginalProjection
open Set Real MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitEdropNativeImpulseMap (chartMap)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open V0903TimeUnitEndpoint (unit)
open V0903TimeOriginalFamily (fill)
open V0903PhysicalNextLaw (rootRow)
open VisitStackAuxiliaryFullLabels (M)
open VisitNativeAncestralDensity (State vol)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitLengthDensity (law lo hi)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory ComparisonEntropySchedule
open GibbsCurvature (gibbs scaledPotential)
open GaussianConvolution (smoothedPotential)
open HeatTail (heatLaw)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalNativeTail (Kex)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourcePositionFisher (intrinsic)
open VisitTerminalAllMarkOmega (budget charge)
open V0903QuantitativeTerminalMeans (full low)
open V0903QuantitativePricePolynomial (coeff ou mixed)
open V0903QuantitativeRefresh (before after)
open scoped ENNReal ContDiff
noncomputable section

def qCost (q:ℝ):ℝ≥0∞:=(ENNReal.ofReal (q⁻¹^8)+1)*charge q+
  ENNReal.ofReal (q⁻¹^100)*Data.pricePolynomial q⁻¹

/-- Original eq:project for every noninitial physical prefix. The two
constants outside M/8 are explicit fixed polynomials in L and q⁻¹. -/
theorem actual : ∃ Amin B₀:ℕ,∀{d:ℕ}[Nontrivial (Space d)](D:Data d),Amin≤D.A→0<d→
  let h:=D.H-1
  let ξ:=Precision.ξ D.A D.k D.κ
  let ε:=Precision.ε₀ D.A D.k
  let W:=scaledPotential D.U D.a
  let prior:=gibbs W
  let _ : IsProbabilityMeasure prior:=V0106NativeSourceEntropy.prior_probability D
  let V:=ModerateInitializationEntropy.J W
  let J₁:=smoothedPotential prior (sqrt (1-(1/2:ℝ)^2))
  let η:=physicalCoeffs (unit D.p h)
  ∃ E:B D.p h d≃B D.p h d,⇑(native E)=chartMap D.frame 0 0 ∧
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ),
    let j:=step+1
    let Λ:=phaseLaw D.frame h ξ hist j
    let _ :IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist j).1
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
    let k:=pastLengths j hist
    let a:=fun s:ℝ=>(k,s)
    let k':=fun s:ℝ=>appendScalar j (a s)
    let M':=(D.maximum j Λ).toReal
    let T:=M'+canonicalFisher D.frame h ξ V j k+ξ*sourceMomentumEntropy D.frame h ξ j (gibbs V) k+ε^2
    let R:=sourceRegularizer D.frame h ξ V (1/32) j k
    let G:=(∫s,(preNoiseEntropy D.frame h ξ prior j (a s)).toReal ∂lengthScalarLaw)-
      (∫s,(sourcePhaseEntropy D.frame h ξ (j+1) (gibbs V) (k' s)).toReal ∂lengthScalarLaw)
    let Cnow:=after D h ξ j k
    let N:=fun s=>after D h ξ (j+1) (k' s)
    ∃ old:Joint (Space d)→ℝ,ContDiff ℝ 2 old ∧ (∀x,0<old x) ∧
      let f:=fun s=>obs (native E) (raw old (spareCompletion (η s)))
      let A:=fun s=>full D.L (μ s) (f s) J₁ (η s)
      (∀s∈Ioo lo hi,μ s=densityLaw (vol d (M D.p h)) (f s)) ∧
      Integrable A lengthScalarLaw ∧ Integrable N lengthScalarLaw ∧
      ((∫s,A s ∂lengthScalarLaw)-Cnow)-M'/8-(655360*coeff B₀ D.L)*(R+G+ε^2)-
        (4*coeff B₀ (120*D.q⁻¹^3)*(qCost D.q).toReal)*sqrt D.a*T≤(∫s,N s ∂lengthScalarLaw)-Cnow:=by
  obtain ⟨m₁,B₀,one⟩:=V0903QuantitativeOriginalRootLengths.actual
  obtain ⟨m₂,two⟩:=V0903QuantitativeTimeOriginalBill.actual
  refine ⟨max m₁ m₂,B₀,?_⟩
  intro d _ D hA hd h ξ ε W prior _ V J₁ η
  obtain ⟨E,eE,de,di,source⟩:=two D ((le_max_right _ _).trans hA) hd
  refine ⟨E,eE,?_⟩
  intro hist step j Λ _ μ k a k' M' T R G Cnow N
  obtain ⟨P,old,pLaw,co,po,src,ff,ma,mb,mc,iq,mq,time⟩:=source hist step
  refine ⟨old,co,po,?_⟩
  intro f A
  let i:=rootRow D.p h
  let B:=fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun p=>1/p)
  let C:=fun s=>low D.L (μ s) (f s) J₁ (η s) i (fun _=>0)
  let Q:=fun s=>before D h ξ j (a s)
  let J₀:=smoothedPotential prior 1
  let I:=ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
  let ν:=heatLaw prior 1
  let K:=Kex Λ ν
  let t:=budget D step Λ ν I
  let J:=qCost D.q
  let b:=|mixed B₀ D.L|
  let g:=ou D.L
  let ℓ:=law d step
  have hℓ:ℓ=lengthScalarLaw:=V0903QuantitativeScalarLength.actual d step
  have hL:1≤(D.L:ℝ):=by exact_mod_cast D.pars.2.2
  have cPos:=V0903QuantitativeTerminalCoupon.cutoff_pos hL
  obtain ⟨first,lower⟩:=one D ((le_max_left _ _).trans hA) hd E eE de di hist step P f pLaw
    (fun s hs=>⟨(src s hs).1,(src s hs).2.1,(src s hs).2.2.1,(src s hs).2.2.2.1⟩) ff
  have mEq:=V0903QuantitativeClockIndex.maximum D step j Λ
  obtain ⟨ft,fm,te,_,_,ipr,ep⟩:=V0903QuantitativeNativeBudgetAmount.actual D hist step P pLaw.2.1 pLaw.2.2 pLaw.1
  have fM:D.maximum step Λ≠⊤:=mEq.symm ▸ fm
  have fJ:J≠⊤:=by dsimp [J,qCost,charge,Data.pricePolynomial];finiteness
  have nG:0≤G:=V0903QuantitativeRefreshActual.heat_nonnegative D hist step
  have nR:0≤R:=by linarith only [show 0≤I.toReal from ENNReal.toReal_nonneg,show I.toReal≤131072*R from ipr]
  have ng:0≤g:=mul_nonneg V0106BracketTariff.cost_pos.le (by positivity)
  have finiteA := V0903QuantitativeRefreshActual.finite D hist step
  have nN:Integrable N lengthScalarLaw:=(V0903OriginalOutputIntegral.actual D h hist j finiteA).1
  have nN':Integrable N ℓ:=hℓ.symm ▸ nN
  have fee: (∫⁻s,ENNReal.ofReal |N s-Q s| ∂ℓ)≤ENNReal.ofReal (g*G):=by
    rw [hℓ];exact V0903QuantitativeRefreshActual.actual D hist step
  obtain ⟨iDiff,raw⟩:=V0903QuantitativeRealFourBill.actual D step Λ A B C Q N J t I K b g G
    fJ ft ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top fM (abs_nonneg _) ng nG
    (ma.sub mb) (mb.sub mc) iq (mq.sub nN'.aestronglyMeasurable) first (lower _ cPos) time fee
  have iA:Integrable A ℓ:=by
    have e:(A-N)+N=A:=sub_add_cancel _ _
    exact e ▸ iDiff.add nN'
  have btran:0≤4*(D.a*(1/2:ℝ))^2:=by positivity
  have bup:4*(D.a*(1/2:ℝ))^2≤1:=by nlinarith only [mul_self_le_mul_self D.pars.1.le D.pars.2.1]
  have na:0≤V0903QuantitativePricePolynomial.first D.L:=by
    unfold V0903QuantitativePricePolynomial.first;positivity
  have nt:0≤V0903QuantitativePricePolynomial.time D.L (4*(D.a*(1/2:ℝ))^2):=by
    unfold V0903QuantitativePricePolynomial.time;positivity
  have hP:V0903QuantitativeRealFourBill.cost D b g≤coeff B₀ D.L:=by
    have fa:=V0903QuantitativePricePolynomial.first_exact D.L
    have tb:=V0903QuantitativePricePolynomial.time_exact (L:=(D.L:ℝ)) btran
    unfold V0903QuantitativeRealFourBill.cost V0903QuantitativeRealFourBill.firstFactor V0903QuantitativeRealFourBill.timeFactor
    rw [←fa,←tb,ENNReal.toReal_ofReal na,ENNReal.toReal_ofReal nt]
    exact V0903QuantitativePricePolynomial.dominates B₀ (zero_le_one.trans hL) btran bup
  let e:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+K.toReal)
  have sumPos:0≤4*(D.a*(J.toReal*t.toReal)+I.toReal)+e+G:=by
    have ne:0≤e:=by dsimp only [e];positivity
    have nda:=D.pars.1.le
    positivity
  have cost:=mul_le_mul_of_nonneg_right hP sumPos
  have ineq:((∫s,A s ∂lengthScalarLaw)-Cnow)-M'/8-
      coeff B₀ D.L*(4*(D.a*(J.toReal*t.toReal)+I.toReal)+e+G)≤(∫s,N s ∂lengthScalarLaw)-Cnow:=by
    change (∫s,(A-N) s ∂ℓ)≤_ at raw
    rw [integral_sub' iA nN',mEq] at raw
    change _≤M'/8+V0903QuantitativeRealFourBill.cost D b g*(4*(D.a*(J.toReal*t.toReal)+I.toReal)+e+G) at raw
    rw [hℓ] at raw
    linarith only [raw,cost]
  obtain ⟨lq,asq⟩:=V0903QuantitativeFinalPrices.schedule D
  have pm:=V0903QuantitativePricePolynomial.mono B₀ (zero_le_one.trans hL) lq
  have last:=V0903QuantitativeFinalPrices.price (V0903QuantitativePricePolynomial.coeff_nn B₀ (zero_le_one.trans hL))
    pm D.pars.1.le asq (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) nR (sq_nonneg ε) nG ipr ep ineq
  have et:t.toReal=T:=te
  rw [et,add_right_comm R (ε^2) G] at last
  exact ⟨fun s hs=>(src s hs).1,hℓ ▸ iA,nN,last⟩

end
end ColdStartV13.V0903QuantitativeOriginalProjection
#assert_standard_axioms ColdStartV13.V0903QuantitativeOriginalProjection.actual
