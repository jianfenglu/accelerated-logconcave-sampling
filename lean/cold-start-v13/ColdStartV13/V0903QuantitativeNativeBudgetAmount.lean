import ColdStartV13.V0903OriginalTwoPrice
import ColdStartV13.V0903QuantitativeClockIndex
import ColdStartV13.V0903QuantitativeTailDebit
import ColdStartV13.VisitTerminalAllMarkOmega
import ColdStartV13.VisitTerminalRoughCanonicalSource
import ColdStartV13.VisitGainTimeTableMaximumFinite
import ColdStartV13.VisitTerminalNativeTail

/-! Literal identification of the terminal-array budget with the paper's
scheduled T. Both operands of the conditional KL use the same physical
Gibbs target, and the index change is only that of the fresh length law. -/
namespace ColdStartV13.V0903QuantitativeNativeBudgetAmount
open MeasureTheory ProbabilityTheory InformationTheory Real
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitJointPhaseWhite (Joint)
open GibbsCurvature (gibbs scaledPotential)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open RelativeDeBruijn (densityLaw)
open RandomLengthDisintegration (pastLengths)
open KineticCanonicalFisherHistory (canonicalFisher)
open KineticActualHistoryAveraging (sourceRegularizer sourceMomentumEntropy)
open VisitTerminalNativeTail (Kex)
open VisitTerminalAllMarkOmega (budget)
open scoped ENNReal ContDiff
noncomputable section

theorem actual {d:ℕ}(D:Data d)(hist:ℕ→ℝ×ℝ)(step:ℕ)(P:Joint (Space d)→ℝ)
    (cP:ContDiff ℝ 2 P)(pP:∀z,0<P z):
    let n:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let h:=pastLengths (step+1) hist
    let W:=scaledPotential D.U D.a
    let V:=ModerateInitializationEntropy.J W
    let ν:=heatLaw (gibbs W) 1
    let Λ:=phaseLaw D.frame n ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame n ξ hist (step+1)).1
    let I:=ENNReal.ofReal (rms Λ (intrinsic (dens P) (smoothedPotential (gibbs W) 1)))
    let K:=Kex Λ ν
    let T:=budget D step Λ ν I
    let R:=sourceRegularizer D.frame n ξ V (1/32) (step+1) h
    let I':=canonicalFisher D.frame n ξ V (step+1) h
    let K':=sourceMomentumEntropy D.frame n ξ (step+1) (gibbs V) h
    let M:=D.maximum (step+1) Λ
    let ε:=Precision.ε₀ D.A D.k
    Λ.map (WithLp.toLp 2)=densityLaw volume P →
      T≠⊤ ∧ M≠⊤ ∧ T.toReal=M.toReal+I'+ξ*K'+ε^2 ∧ I.toReal=I' ∧ K.toReal=K' ∧
      I.toReal≤131072*R ∧ (2:ℝ)^(-4*(D.L:ℝ))*(1+I.toReal+K.toReal)≤ε^2+131072*R:=by
  intro n ξ h W V ν Λ _ I K T R I' K' M ε law
  have hξ:0<ξ:=(VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  have hW : Integrable (fun x=>exp (-W x)) volume :=
    GibbsCurvature.scaled_integrable D.pars.1 (GibbsCurvature.gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode)
  obtain ⟨prob,_,_,kl,_,_⟩:=VisitTerminalRoughCanonicalSource.actual D n hξ hist step
  let :IsProbabilityMeasure ν:=prob
  have nf:=VisitGainTimeTableMaximumFinite.fin D step Λ ν kl
  have me:D.maximum step Λ=M:=V0903QuantitativeClockIndex.maximum D step (step+1) Λ
  obtain ⟨ie,ipr⟩:=V0903OriginalFisherMatch.price D.frame n hξ hist step P cP pP W hW law
  change I.toReal=I' at ie
  change I.toReal≤131072*R at ipr
  have r: (1/32:ℝ)^2/128*I.toReal+ξ*K.toReal=R:=
    V0903OriginalFisherMatch.two D.frame n hξ hist step P cP pP W hW law
  have ke:K.toReal=K':=by
    have g:(1/32:ℝ)^2/128*I'+ξ*K.toReal=(1/32:ℝ)^2/128*I'+ξ*K':=by
      have r' := r
      rw [ie] at r'
      exact r'
    exact mul_left_cancel₀ hξ.ne' (add_left_cancel g)
  have iN:I≠⊤:=ENNReal.ofReal_ne_top
  have kN:K≠⊤:=ENNReal.ofReal_ne_top
  have n₁:(D.maximum step Λ+I)≠⊤:=ENNReal.add_ne_top.mpr ⟨nf,iN⟩
  have n₂:(ENNReal.ofReal ξ*K)≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top kN
  have n₃:(D.maximum step Λ+I+ENNReal.ofReal ξ*K)≠⊤:=ENNReal.add_ne_top.mpr ⟨n₁,n₂⟩
  have n₄:(ENNReal.ofReal ε)^2≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have tN:T≠⊤:=ENNReal.add_ne_top.mpr ⟨n₃,n₄⟩
  have he:0≤ε:=(V0903QuantitativeTailDebit.scale D).1.le
  have eq:T.toReal=M.toReal+I'+ξ*K'+ε^2:=by
    change (D.maximum step Λ+I+ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2).toReal=_
    rw [ENNReal.toReal_add n₃ n₄,ENNReal.toReal_add n₁ n₂,ENNReal.toReal_add nf iN,
      ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hξ.le,ENNReal.toReal_ofReal he,me,ie,ke]
  have endp:=V0903QuantitativeTailDebit.ends D (I:=I.toReal) (K:=K.toReal)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  change _ ≤ ε^2+131072*((1/32:ℝ)^2/128*I.toReal+ξ*K.toReal) at endp
  rw [r] at endp
  exact ⟨tN,me ▸ nf,eq,ie,ke,ipr,endp⟩
end
end ColdStartV13.V0903QuantitativeNativeBudgetAmount
#assert_standard_axioms ColdStartV13.V0903QuantitativeNativeBudgetAmount.actual
