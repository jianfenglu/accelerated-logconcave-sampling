import ColdStartV13.VisitImpulseLocalGPolynomial
import ColdStartV13.VisitImpulseLocalLeadingClock
/-! Clenshaw–Curtis collapse of the actual local spare component.
The left side is the integral of Δ_G, not an integral of Rloc. -/
namespace ColdStartV13.VisitImpulseLocalClockExactRule
open Set Finset MeasureTheory Polynomial
open scoped Polynomial
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalGPolynomial ColdStartV13.VisitImpulseLocalLeadingClock
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem rule_delta (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z v:Z):
    localRule C.p (fun t=>delta C hr hr1 x true t z v)=
      ∫t in (0:ℝ)..1,delta C hr hr1 x true t z v:=by
  let J:=Option (Bool×Cube C.p)
  let P:J→ℝ[X]:=fun j=>j.elim (Polynomial.C 1) (fun k=>spareP C.p k.1 k.2)
  let a:J→E:=fun j=>j.elim (-v.2) (fun k=>
    if k.1 then row C hr hr1 x k.2 z else -fderiv ℝ (row C hr hr1 x k.2) z v)
  have hp(j:J): (P j).natDegree≤(2^C.p)^2+1:=by
    rcases j with _|⟨b,k⟩
    · simp [P]
    · exact spare_nat C.p b k
  have he:polyFamily univ P a=fun t=>delta C hr hr1 x true t z v:=by
    funext t
    unfold polyFamily
    change (∑ j:Option (Bool×Cube C.p),(P j).eval t • a j)=_
    rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
    have h0:(P none).eval t • a none=-v.2:=by simp [P,a]
    have h₁(j:Cube C.p):(P (some (false,j))).eval t • a (some (false,j))=
        -(wgt C false t j • fderiv ℝ (row C hr hr1 x j) z v):=by
      change (spareP C.p false j).eval t • (-fderiv ℝ (row C hr hr1 x j) z v)=_
      have he:(spareP C.p false j).eval t=wgt C false t j:=spare_eval C.p false t j
      rw [he,smul_neg]
    have h₂(j:Cube C.p):(P (some (true,j))).eval t • a (some (true,j))=
        wgt C true t j • row C hr hr1 x j z:=by
      change (spareP C.p true j).eval t • row C hr hr1 x j z=_
      exact congrArg (fun b:ℝ=>b • row C hr hr1 x j z)
        (show (spareP C.p true j).eval t=wgt C true t j from spare_eval C.p true t j)
    rw [h0]
    simp_rw [h₁,h₂]
    rw [sum_neg_distrib,delta,dot_spare,value_space]
    abel
  rw [←he]
  exact localRule_poly C.p C.p1 _ _ _ (fun j _=>hp j)

theorem actual_zero (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z:Z) (j:Clock C.p):
    localResidual C.frame hr hr1 (node ((2^C.p)^2) j) (x,z)=0:=by
  apply LocalResidualNodes.actual_residual_at_quadrature
  exact C.p1

/-- Local equation (6.5) integrated first in clock time, then sampled at the
actual N₀+1 nodes. No density, tail, or Fit approximation premise. -/
theorem leading (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z v:Z):
    let F:=out C r x
    let Cfit:=clockRow C hr hr1 x false
    let R:=localResidual C.frame hr hr1
    let H:=fun t=>fderiv ℝ (fun y:Z=>R t (x,y)) z v-
      (1/2:ℝ) • fderiv ℝ F (Cfit t z) (delta C hr hr1 x false t z v)
    (∫t in (0:ℝ)..1,delta C hr hr1 x true t z v)=
      localRule C.p (fun u=>(1/2:ℝ) • (q0 C r x-F (Cfit 0 z))-v.2+
        (∫t in (0:ℝ)..u,H t)):=by
  intro F Cfit R H
  rw [←rule_delta C hr hr1 x z v]
  unfold localRule
  apply sum_congr rfl
  intro j _
  apply congrArg (fun w:E=>clenshawCurtis (gridN C.p) j • w)
  have h:=integrated C hr hr1 x z v (node_mem_unitInterval ((2^C.p)^2) j)
  have hz:=actual_zero C hr hr1 x z j
  simpa only [R,F,Cfit,H,hz,add_zero] using h
end
end ColdStartV13.VisitImpulseLocalClockExactRule
#print axioms ColdStartV13.VisitImpulseLocalClockExactRule.rule_delta
#print axioms ColdStartV13.VisitImpulseLocalClockExactRule.actual_zero
#print axioms ColdStartV13.VisitImpulseLocalClockExactRule.leading
