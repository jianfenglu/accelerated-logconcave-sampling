import ColdStartV13.V0903OriginalSeedMaximum
import ColdStartV13.V0903SeedAssembleTariff

namespace ColdStartV13.V0903SeedOriginalBudget
open MeasureTheory ProbabilityTheory Real
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal
noncomputable section
/-- This is definitionally the stock VisitEdropInitialPaidSignedQ.budget on
the actual seed; applies to the true heat target and any physical clock. -/
theorem entrance {d:ℕ}(D:Data d)(j:ℕ)(ν:Measure (Space d))[IsProbabilityMeasure ν]:
    D.maximum j (seedLaw d)+(0:ℝ≥0∞)+ENNReal.ofReal (Precision.ξ D.A D.k D.κ)*
      Data.excess (seedLaw d) ν+ENNReal.ofReal (Precision.ε₀ D.A D.k)^2=
        ENNReal.ofReal (Precision.ε₀ D.A D.k)^2:=by
  rw [V0903OriginalSeedMaximum.actual,V0903OriginalSeedMaximum.excess_target]
  simp

/-- No finiteness shortcut: the real conversion is exact, including the
unnormalized q-only clock coefficient selected by the genuine invoice. -/
theorem real_charge {d:ℕ}(D:Data d)(step:ℕ)(ν:Measure (Space d))[IsProbabilityMeasure ν]
    (P:ℝ≥0∞):
    (P*ENNReal.ofReal D.a*(D.maximum step (seedLaw d)+(0:ℝ≥0∞)+
      ENNReal.ofReal (Precision.ξ D.A D.k D.κ)*Data.excess (seedLaw d) ν+
      ENNReal.ofReal (Precision.ε₀ D.A D.k)^2)).toReal=
        P.toReal*D.a*(Precision.ε₀ D.A D.k)^2:=by
  rw [entrance,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal D.pars.1.le,
    ENNReal.toReal_ofReal (Precision.ε₀_pos ((by decide : 1≤16).trans D.k16)).le]

/-- A real source bill and the original heat split carry no last hidden
price. This is scalar composition only; no analytic input is asserted. -/
theorem wire {A H H₀ G R I P Q a ε L N:ℝ} (hb:A-H₀≤P*a*ε^2+6000*a*I)
    (hg:G=A-H)(hh:H₀≤12*L*I)(ir:I=131072*R)(ii:0≤I)
    (b:N≥-(65536*G+33/2*H)) (ha:0≤a)(ha₁:a≤1)(hQ:P≤Q)(Qn:0≤Q):
    -((65536-33/2)*G+(33/2)*(12*L+6000)*131072*R+(33/2)*Q*sqrt a*ε^2)≤N:=by
  have hh₁ := mul_nonneg (sqrt_nonneg a) (sub_nonneg.mpr (sqrt_le_one.mpr ha₁))
  have as:a≤sqrt a:=by nlinarith only [sq_sqrt ha,hh₁]
  have aq:=mul_le_mul_of_nonneg_right (mul_le_mul hQ as ha Qn) (sq_nonneg ε)
  have mI:=mul_le_mul_of_nonneg_right ha₁ ii
  have htariff:A≤(12*L+6000)*I+Q*sqrt a*ε^2:=by nlinarith only [hb,hh,mI,aq]
  rw [ir] at htariff
  linarith only [b,hg,htariff]
end
end ColdStartV13.V0903SeedOriginalBudget
#assert_standard_axioms ColdStartV13.V0903SeedOriginalBudget.entrance
#assert_standard_axioms ColdStartV13.V0903SeedOriginalBudget.real_charge
#assert_standard_axioms ColdStartV13.V0903SeedOriginalBudget.wire
#print axioms ColdStartV13.V0903SeedOriginalBudget.real_charge
