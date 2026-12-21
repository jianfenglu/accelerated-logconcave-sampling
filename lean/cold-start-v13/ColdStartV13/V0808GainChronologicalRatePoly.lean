import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalFTCPrice
import ColdStartV13.V0808GainStarNormalPoly

/-! The actually paid chronological rate uses one fixed polynomial in
q⁻¹ times √a, uniformly in dimension and paths. The 10/9 mixed Fejér
factor, all cutoff factors, and the original direct bill are retained. -/
namespace ColdStartV13.V0808GainChronologicalRatePoly
open ClockScheduledHstarPrice (Data)
open V0808GainChronologicalMixedPaid (PF PG coeff)
open V0808GainChronologicalPaidError (cost)
open V0808GainChronologicalRatePaid (K)
open V0808GainChronologicalFTCPrice (eta)
open V0808GainTimeSharedCoefficient (QEnvelope)
open private RP EP rQ rBits rConst rAdd rMul rPow rSqrt eAdd eMul eOfReal eConst rToReal pWidth
  from ColdStartV13.V0808GainStarNormalPoly
open scoped ENNReal
noncomputable section

private theorem pP : EP (fun _ C=>V0808GainSquareBills.P C) := by
  simp only [V0808GainSquareBills.P,Data.pricePolynomial]
  repeat first
    | exact rQ
    | apply eAdd
    | apply eMul
    | apply eOfReal
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity
    | apply eConst; norm_num

private theorem pCut : EP (fun _ C=>ENNReal.ofReal (VisitLengthEnds.cutoffConstant C.L)) := by
  simp only [VisitLengthEnds.cutoffConstant]
  repeat first
    | exact rBits
    | apply eOfReal
    | apply rMul
    | apply rPow
    | apply rConst; positivity

private theorem pTail : EP (fun _ C=>V0808GainTailNumerics.coeff C) := by
  apply eConst
  exact ENNReal.ofReal_ne_top

private theorem pA : EP (fun _ C=>V0808GainSquareBills.A C) :=
  eAdd (eMul pCut pP) pTail

set_option maxHeartbeats 1800000 in
private theorem pTrueΩ : EP (fun _ C=>V0808GainChronologicalJointPaid.trueΩ C) := by
  simp only [V0808GainChronologicalJointPaid.trueΩ,V0808GainBookTrueAverage.qPrice,
    VisitTerminalAllMarkOmega.charge,VisitTerminalAllMarkOmega.initialPolynomial,
    VisitTerminalAllMarkOmega.localPolynomial,Data.pricePolynomial,VisitScheduledInverseScore.priceC,
    VisitSkewMarkPolynomial.P,VisitSkewMarkPolynomial.skewC]
  repeat first
    | exact rQ
    | apply eAdd
    | apply eMul
    | apply eOfReal
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity
    | apply eConst; norm_num

set_option maxHeartbeats 1800000 in
private theorem pSignedTail : EP (fun _ C=>V0808GainBookPhysicalPairedSignedNativeOmegaAv.charge₁ C) := by
  simp only [V0808GainBookPhysicalPairedSignedNativeOmegaAv.charge₁,
    V0808GainGridOptionOmega.poly,V0808GainGridOptionOmega.matrixP,
    V0808GainGridBareMotion.bareP,VisitCoefficientPrecisionCeiling.cap,
    Data.pricePolynomial,VisitScheduledInverseScore.priceC,VisitSkewMarkPolynomial.P,
    VisitSkewMarkPolynomial.skewC]
  repeat first
    | exact rQ
    | apply eAdd
    | apply eMul
    | apply eOfReal
    | apply rAdd
    | apply rMul
    | apply rPow
    | apply rConst; positivity
    | apply eConst; norm_num

private theorem pSignedΩ : EP (fun _ C=>V0808GainBookPhysicalPairedSignedNativeOmegaAv.Ωcharge C) :=
  eAdd pTrueΩ pSignedTail

private theorem pΩ : EP (fun _ C=>V0808GainChronologicalJointPaid.Ωcoeff C) :=
  eAdd pTrueΩ pSignedΩ

private theorem pAv : EP (fun _ C=>V0808GainChronologicalJointPaid.Avcoeff C) :=
  eAdd (eAdd (eMul pCut pTrueΩ) pTail)
    (eAdd (eMul pCut pSignedΩ) (eMul (eConst 2 (by norm_num)) pTail))

private theorem pF : EP (fun _ C=>PF C) :=
  eMul (eConst 9 (by norm_num)) (eAdd (eAdd (eAdd pP pΩ) pA) pAv)

private theorem pG : EP (fun _ C=>PG C) := by
  unfold PG
  exact eAdd (eAdd (eAdd (eAdd
    (eMul (eConst 4 (by norm_num)) (eAdd (eAdd (eConst 1 (by norm_num)) pΩ) pAv))
    (eMul (eConst 2 (by norm_num)) (eAdd (eAdd (eConst 1 (by norm_num)) pCut) pTail)))
    pP) pA) (eConst 1 (by norm_num))

private theorem pMix (L : ℕ) : RP (fun _ C=>coeff L C) := by
  have hF := rSqrt (rAdd (rToReal pF) (rConst 1 zero_le_one))
  have hG := rSqrt (rAdd (rToReal pG) (rConst 1 zero_le_one))
  exact rMul (rMul (rMul (pWidth L) (rConst (Real.exp 3) (Real.exp_pos _).le)) hF) hG

private theorem pCost (L : ℕ) : RP (fun _ C=>cost L C) :=
  rAdd (pMix L) (rAdd (rToReal pP) (rToReal pA))

theorem nonneg {d : ℕ} (C : Data d) : 0≤eta C := by
  obtain ⟨_,_,_,h⟩ := pCost K
  unfold eta
  exact mul_nonneg (mul_nonneg (by norm_num) (h d C).1) (Real.sqrt_nonneg _)

theorem envelope (ok : ∀ {d : ℕ},Data d→Prop) : QEnvelope eta ok := by
  obtain ⟨m,B,hB,h⟩ := rMul (rConst 2 (by norm_num)) (pCost K)
  exact ⟨0,m,B,hB,fun {d} C _ _=>mul_le_mul_of_nonneg_right (h d C).2 (Real.sqrt_nonneg _)⟩

end
end ColdStartV13.V0808GainChronologicalRatePoly
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePoly.nonneg
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePoly.envelope
