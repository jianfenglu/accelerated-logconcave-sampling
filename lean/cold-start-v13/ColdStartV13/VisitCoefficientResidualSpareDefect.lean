
import ColdStartV13.VisitCoefficientScheduledValuePrice
import ColdStartV13.VisitCoefficientResidualTwoPorts
namespace ColdStartV13.VisitCoefficientResidualSpareDefect
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficientDerivativeFixture ColdStartV13.VisitCoefficientScheduledRawDerivative
open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientNativePortEnd
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitCoefficientRawRatePieces
open ColdStartV13.VisitGaussianInitialMismatch
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem price (C:Data d) (r:ℝ) (x:E) (φ:E≃E)
    (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (t B:ℝ)
    (hF:∀z,Frows C r A Ψ x t 0 (1/2) z-Frows C r A Ψ x t 1 (1/2) z=H C r x φ (Ψ t z).1):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let F:=Frows C r A Ψ x
    let U:=fun v=>Qval C.p F t v (1/2)-F t v (1/2)
    (MemLp (U 0) 2 Γ ∧ rms Γ (U 0)≤B)→
    (MemLp (U 1) 2 Γ ∧ rms Γ (U 1)≤B)→
    let D:=Raw C r x Ψ A t true true true φ (vec C r A x φ)
    MemLp D 2 Γ ∧ rms Γ D≤B :=by
  intro Γ F U H₀ H₁ D
  have eq:D=(1/2:ℝ) • (U 0-U 1):=by
    funext z
    have hN:(
      ∑j:Cube C.p,VisitCoefficientAllClockRows.coeff C.p C.q C.L r t true true true j • sample C r x Ψ A j z)
      =VisitCoefficientRawRatePieces.native C.p C.q C.L r t F true true z:=rfl
    have hR:observe φ Ψ (vec C r A x φ) t true true true z=(1/2:ℝ) • H C r x φ (Ψ t z).1:=by
      have h: (fderiv ℝ (Prod.snd:Z→E) (Ψ t z))=ContinuousLinearMap.snd ℝ E E:=fderiv_snd
      change (fderiv ℝ (Prod.snd:Z→E) (Ψ t z)) (vec C r A x φ (Ψ t z))=_
      rw [h];rfl
    calc D z=(∑j:Cube C.p,VisitCoefficientAllClockRows.coeff C.p C.q C.L r t true true true j • sample C r x Ψ A j z)-
      observe φ Ψ (vec C r A x φ) t true true true z:=by simp only [D,Raw,VisitCoefficientAllClockRows.datum,ite_true,zero_add]
     _=(1/2:ℝ) • (Qval C.p F t 0 (1/2) z-Qval C.p F t 1 (1/2) z)-(1/2:ℝ) • H C r x φ (Ψ t z).1:=by
       rw [hN,expand C.p C.p1,hR]
       rfl
     _=((1/2:ℝ) • (U 0-U 1)) z:=by
       rw [←hF z]
       simp only [Pi.smul_apply,Pi.sub_apply,U,smul_sub]
       abel
  rw [eq]
  exact VisitCoefficientDerivativeBudget.spare Γ B (U 0) (U 1) H₀ H₁
end
end ColdStartV13.VisitCoefficientResidualSpareDefect
#print axioms ColdStartV13.VisitCoefficientResidualSpareDefect.price

