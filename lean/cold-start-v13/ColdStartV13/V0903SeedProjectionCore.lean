import ColdStartV13.V0903OriginalOutputIntegral
import ColdStartV13.V0903SeedOriginalFullMean
import ColdStartV13.V0903SeedOriginalBudget
import ColdStartV13.V0903SeedTargetEntrance
import ColdStartV13.V0903SeedAssembleTariff
import ColdStartV13.V0903QuantitativeTerminalMeans

namespace ColdStartV13.V0903SeedProjectionCore
open Set Real MeasureTheory ProbabilityTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitSubarrayCoordinates (spareCompletion)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open V0903TimeOriginalFamily (fill)
open VisitStackAuxiliaryFullLabels (M)
open VisitNativeAncestralDensity (vol)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open RelativeDeBruijn (densityLaw)
open KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory ComparisonEntropySchedule
open GibbsCurvature (gibbs scaledPotential)
open V0903QuantitativeTerminalMeans (full)
open V0903QuantitativeRefresh (after)
open V0106NativeSourceEntropy (prior_probability)
open VisitImpulseNativeRootAvLog (ref)
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal
noncomputable section

/-- Initial, as opposed to positive history. Holds on the SAME native chart
(and in fact on every original reduced native chart with the stated jets).
The old seed likelihood is identically 1, but the true first successor is
not the seed and retains its unchanged heat/Gibbs reference. -/
theorem actual {d:ℕ}[Nontrivial (Space d)](D:Data d)(h0:D.U 0=0)(hm:∀x,D.U 0≤D.U x)
    (hist:ℕ→ℝ×ℝ) (E:B D.p (D.H-1) d≃B D.p (D.H-1) d) (de:ContDiff ℝ 3 E) (di:ContDiff ℝ 3 E.symm)
    (ζ:Reduction D.p ((D.H-1)+1))(J:Space d→ℝ)(Q:ℝ≥0∞):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let ε:=Precision.ε₀ D.A D.k
    let V:=ModerateInitializationEntropy.J (scaledPotential D.U D.a)
    letI : IsProbabilityMeasure (ref D):=prior_probability D
    let η:=physicalCoeffs ζ
    let Λ:=seedLaw d
    let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
    let old:Joint (Space d)→ℝ:=fun _=>1
    let f:=fun s=>obs (native E) (raw old (spareCompletion (η s)))
    let Cf:=fun s=>full D.L (μ s) (f s) J (η s)
    let k:=pastLengths 0 hist
    let k':=fun s=>appendScalar 0 (k,s)
    let N:=fun s:ℝ=>after D h ξ 1 (k' s)
    let Cnow:=after D h ξ 0 k
    let M':=(D.maximum 0 Λ).toReal
    let I₀:=canonicalFisher D.frame h ξ V 0 k
    let R:=sourceRegularizer D.frame h ξ V (1/32) 0 k
    let G:=(∫s,(preNoiseEntropy D.frame h ξ (ref D) 0 (k,s)).toReal ∂lengthScalarLaw)-
      (∫s,(sourcePhaseEntropy D.frame h ξ 1 (gibbs V) (k' s)).toReal ∂lengthScalarLaw)
    (∫⁻s,preNoiseEntropy D.frame h ξ (ref D) 0 (k,s) ∂lengthScalarLaw)≠⊤ →
    (Integrable N lengthScalarLaw ∧
      -((65536-33/2)*G+(33/2)*(12*D.L+6000)*131072*R+
        (33/2)*Q.toReal*sqrt D.a*ε^2)≤∫s,N s ∂lengthScalarLaw) →
    (∀s∈Icc (0:ℝ) (1/16),μ s=densityLaw (vol d (M D.p h)) (f s) ∧ Cf s=0) ∧
      M'=0 ∧ Cnow=0 ∧ Integrable Cf lengthScalarLaw ∧ Integrable N lengthScalarLaw ∧
      ((∫s,Cf s ∂lengthScalarLaw)-Cnow)-M'/8-
        V0903SeedAssembleTariff.coef D.L*(R+G+ε^2)-
          V0903SeedAssembleTariff.clock Q.toReal*sqrt D.a*(I₀+ε^2)≤
        (∫s,N s ∂lengthScalarLaw)-Cnow:=by
  intro h ξ ε V η Λ μ old f Cf k k' N Cnow M' I₀ R G af sp
  let : IsProbabilityMeasure (ref D):=prior_probability D
  have row(s:ℝ)(hs:s∈Icc (0:ℝ) (1/16)):μ s=densityLaw (vol d (M D.p h)) (f s) ∧ Cf s=0:=
    ⟨(V0903OriginalSeedChart.actual D.p1 E de di ζ hs).1,
     V0903SeedOriginalFullMean.actual D.p1 E de di ζ hs D.L J⟩
  obtain ⟨iC,zC⟩:=V0903SeedOriginalFullMean.integrated (A:=Cf) (fun s hs=>(row s hs).2)
  have m:M'=0:=by change (D.maximum 0 (seedLaw d)).toReal=0;rw [V0903OriginalSeedMaximum.actual,ENNReal.toReal_zero]
  have c:Cnow=0:=V0903OriginalSeedZero.now_zero D.frame h ξ D.L (by exact_mod_cast D.pars.2.2) k _
  obtain ⟨iN,pay⟩:=sp
  have i:0≤I₀:=canonicalFisher_nonneg _ _ _ _ _ _
  obtain ⟨_,_,_,dR⟩:=V0903SeedTargetEntrance.actual D h0 hm h ξ k
  change I₀=131072*R at dR
  have r:0≤R:=by linarith only [i,dR]
  have g:0≤G:=V0903OriginalOutputIntegral.gap_nonnegative D h hist 0 af
  have final:=V0903SeedAssembleTariff.actual r g (show 0≤(D.L:ℝ) by positivity) i
    (show 0≤Q.toReal from ENNReal.toReal_nonneg) pay
  refine ⟨row,m,c,iC,iN,?_⟩
  rw [zC,m,c]
  simpa only [sub_zero,zero_div,zero_sub] using final
end
end ColdStartV13.V0903SeedProjectionCore
#assert_standard_axioms ColdStartV13.V0903SeedProjectionCore.actual
#print axioms ColdStartV13.V0903SeedProjectionCore.actual
