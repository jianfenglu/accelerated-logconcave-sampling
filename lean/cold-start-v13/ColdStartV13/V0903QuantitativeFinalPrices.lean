import ColdStartV13.V0903QuantitativeTerminalCoupon
import ColdStartV13.VisitCoefficientPrecisionCeiling

/-! Collection of the *four* native price expressions. All cutoff and
large-L constants are spent on the direct term only. They never alter
the coefficient 1/8 on the physical maximum. -/
namespace ColdStartV13.V0903QuantitativeFinalPrices
open Real ClockScheduledHstarPrice
noncomputable section

theorem consolidate {A N Current M W E G c Y V a b t g y : ℝ}
    (hc:1≤c)(cy:0≤y)(ne:0≤E)(nw:0≤W)(ng:0≤G)
    (a₀:0≤a)(b₀:0≤b)(t₀:0≤t)(g₀:0≤g)
    (hv:V≤y*E)(hy:Y≤y*E)
    (raw:A-N≤
        a*(c*(W+E)+V)+
        (b+8*c*b^2)*(c*(W+E)+V)+(32*c)⁻¹*(c*(4*M)+Y)+
        2*t*(c*(W+E)+V)+g*G):
    let k:=a+(b+8*c*b^2)+2*t
    let P:=(c+y)*k+y+g
    (A-Current)-M/8-P*(W+E+G)≤N-Current:=by
  intro k P
  have c₀:0<c:=by linarith
  have hInv:0≤(32*c)⁻¹:=by positivity
  have ub:(32*c)⁻¹≤1:=by
    rw [inv_le_one₀ (by positivity)]
    linarith
  have k₀:0≤k:=by dsimp [k];positivity
  have hY:(32*c)⁻¹*Y≤y*E:=by
    calc
      _ ≤ (32*c)⁻¹*(y*E):=mul_le_mul_of_nonneg_left hy hInv
      _ ≤ _:=mul_le_of_le_one_left (mul_nonneg cy ne) ub
  have cup:(32*c)⁻¹*(c*(4*M)+Y)=M/8+(32*c)⁻¹*Y:=by
    rw [mul_add]
    congr 1
    field_simp [c₀.ne'];ring
  rw [cup] at raw
  have q:c*(W+E)+V≤(c+y)*(W+E):=by
    nlinarith only [hv,mul_nonneg cy nw]
  have hE:y*E≤y*(W+E+G):=mul_le_mul_of_nonneg_left (by linarith only [nw,ng]) cy
  have hG:g*G≤g*(W+E+G):=mul_le_mul_of_nonneg_left (by linarith only [nw,ne]) g₀
  have C:0≤(c+y)*k:=by positivity
  have hS:((c+y)*k)*(W+E)≤((c+y)*k)*(W+E+G):=mul_le_mul_of_nonneg_left (by linarith only [ng]) C
  have num:=mul_le_mul_of_nonneg_left q k₀
  dsimp only [P,k] at num hS ⊢
  nlinarith only [raw,hY,num,hE,hG,hS]

/-- Polynomial L-factors on the aT term can be supplied by a fixed
q-polynomial; no L-factor is absorbed into the regularizer or maximum. -/
theorem schedule {d:ℕ}(D:Data d):
    (D.L:ℝ)≤120*D.q⁻¹^3 ∧ D.a≤sqrt D.a:=by
  have h:=VisitCoefficientPrecisionCeiling.ceiling D (p:=VisitPrecisionAverage.endPoint D.L) (by linarith)
  change 1+(10+100*(D.L:ℝ))+3≤120*D.q⁻¹^3 at h
  have hL:0≤(D.L:ℝ):=by positivity
  exact ⟨by linarith only [h,hL],by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg D.pars.1.le (sub_nonneg.mpr D.pars.2.1)]⟩

/-- S is the literal survival estimate 4*(I + a*qPrice*T) and e is its
independent endpoint allowance. With a positive native history, the
scheduled Fisher and endpoint identifications discharge the two remaining
regularizer bounds with their stated constants. -/
theorem price {A N Current M a J T I R e G e₀ P Pq : ℝ}
    (nP:0≤P)(np:P≤Pq)(na:0≤a)(ha:a≤sqrt a)(nt:0≤J*T)
    (_nr:0≤R)(ne:0≤e₀)(ng:0≤G)
    (pi:I≤131072*R)(pe:e≤e₀+131072*R)
    (raw:(A-Current)-M/8-P*(4*(a*(J*T)+I)+e+G)≤N-Current):
    (A-Current)-M/8-(655360*P)*(R+e₀+G)-(4*Pq*J)*sqrt a*T≤N-Current:=by
  have cost:=mul_le_mul_of_nonneg_left
    (show 4*(a*(J*T)+I)+e+G≤4*a*(J*T)+655360*(R+e₀+G) by
      nlinarith only [pi,pe,ne,ng]) nP
  have qa:=mul_le_mul_of_nonneg_right (mul_le_mul np ha na (nP.trans np)) nt
  nlinarith only [raw,cost,qa]
end
end ColdStartV13.V0903QuantitativeFinalPrices
#assert_standard_axioms ColdStartV13.V0903QuantitativeFinalPrices.consolidate
#assert_standard_axioms ColdStartV13.V0903QuantitativeFinalPrices.schedule
#assert_standard_axioms ColdStartV13.V0903QuantitativeFinalPrices.price
