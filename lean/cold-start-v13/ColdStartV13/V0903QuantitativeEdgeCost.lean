import ColdStartV13.V0903QuantitativeTailDebit
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! Neither discarded boundary bill multiplies the physical maximum. The
q^-3 Bₖ price and the q^-577 rough table can both be paid by the
same genuine dyadic endpoint allowance with an absolute multiplier. -/
namespace ColdStartV13.V0903QuantitativeEdgeCost
open Real ClockScheduledHstarPrice
open VisitLengthEnds (tailConstant)
open VisitLengthDensity (hi)
noncomputable section
def unitCost:ℝ:=5529600*exp 1
def y:ℝ:=601*unitCost+1

theorem actual {d:ℕ}(D:Data d){I K:ℝ}(hI:0≤I)(hK:0≤K):
    let e:=(2:ℝ)^(-4*(D.L:ℝ))*(1+I+K)
    let cap:=4*(D.q⁻¹^577*(1+K)+I)
    let Bk:=5*D.a*VisitCoefficientPrecisionCeiling.cap D*K
    0≤y ∧ tailConstant D.L*((cap+e)*hi)≤y*e ∧
      tailConstant D.L*(Bk*hi)+e≤y*e:=by
  intro e cap Bk
  let P:=D.q⁻¹^577*(1+K)+I
  let z:=tailConstant D.L
  have hp:D.q>0:=D.frame.q_pos
  have hq:D.q≤1:=by nlinarith [D.frame.q_ceil,sq_nonneg (D.q-1)]
  have q₁:1≤D.q⁻¹:=(one_le_inv₀ hp).2 hq
  have qpower:D.q⁻¹^3≤D.q⁻¹^577:=pow_le_pow_right₀ q₁ (by decide)
  have np:0≤P:=by dsimp [P];positivity
  have ne:0≤e:=by dsimp [e];positivity
  have ha : 0≤D.a := D.pars.1.le
  have nB:0≤Bk:=by dsimp only [Bk,VisitCoefficientPrecisionCeiling.cap];positivity
  have nz:0≤z:=by dsimp [z,tailConstant];positivity
  have nU:0≤unitCost:=by unfold unitCost;positivity
  have cut:z≤unitCost:=by
    unfold z tailConstant unitCost
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg D.L))
  have rough:z*P≤unitCost*e:=V0903QuantitativeTailDebit.rough D hI hK
  have pc:D.q⁻¹^577*K≤P:=by dsimp only [P];nlinarith only [hI,show 0≤D.q⁻¹^577 from by positivity]
  have Bsmall:Bk≤600*P:=by
    have ha:=mul_le_mul_of_nonneg_right D.pars.2.1 (mul_nonneg (by positivity : 0≤D.q⁻¹^3) hK)
    have m:=mul_le_mul_of_nonneg_right qpower hK
    dsimp only [Bk,VisitCoefficientPrecisionCeiling.cap]
    nlinarith only [ha,m,pc]
  have nE:0≤unitCost*e:=mul_nonneg nU ne
  have h₁:0≤cap+e:=by change 0≤4*P+e;positivity
  have s₁:(cap+e)*hi≤cap+e:=mul_le_of_le_one_right h₁ (by norm_num [hi])
  have s₂:Bk*hi≤Bk:=mul_le_of_le_one_right nB (by norm_num [hi])
  have pe:z*e≤unitCost*e:=mul_le_mul_of_nonneg_right cut ne
  refine ⟨by unfold y;positivity,?_,?_⟩
  · have a:=mul_le_mul_of_nonneg_left s₁ nz
    change z*((4*P+e)*hi)≤y*e
    change z*((4*P+e)*hi)≤z*(4*P+e) at a
    unfold y;nlinarith only [a,rough,pe,nE,ne]
  · have a:=mul_le_mul_of_nonneg_left (s₂.trans Bsmall) nz
    change z*(Bk*hi)+e≤y*e
    unfold y;nlinarith only [a,rough,nE]
end
end ColdStartV13.V0903QuantitativeEdgeCost
#assert_standard_axioms ColdStartV13.V0903QuantitativeEdgeCost.actual
