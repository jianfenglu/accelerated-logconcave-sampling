import ColdStartV13.VisitGaussianOffTreeSolve

open private ColdStartV13.VisitCoefficients.thetaG_bound from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianOffTreeReadRates
open Set Finset
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients
noncomputable section
variable {d:ℕ}

/-- Complete dyadic absorption for the literal variable-speed integrals:
the missing speed factor costs a universal number of bits, not a
new hypothesis on r, δ or R. -/
theorem stencils (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (n:ℕ):
    let D:=base C
    let ψ:=R^2/(C.L:ℝ)
    let η:=D⁻¹^(n+28)
    (3*r)*(C.L*η)+(δ/ψ)*(C.L*η)≤D⁻¹^n ∧
      δ*(2*η)+(2*r*ψ)*η≤D⁻¹^n:=by
  intro D ψ η
  obtain ⟨hr,hR,hD₂,_,hL,_,hδ,hψ,_,_,_,_⟩:=VisitGaussianOffTreeFitScale.budget C
    h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  have hD:0<D:=lt_of_lt_of_le (by norm_num) hD₂
  have hD1:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  have hδ0:0≤δ:=(by norm_num:(0:ℝ)≤1/2).trans h.speed
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (zero_lt_one.trans_le C.pars.2.2)
  have hψ0:0<ψ:=div_pos (sq_pos_of_pos hR) hLn
  have hψ1:ψ≤1:=by
    apply (div_le_one hLn).2
    exact (pow_le_one₀ hR.le (h.ratio_hi.trans (by norm_num)) (n:=2)).trans
      (by exact_mod_cast C.pars.2.2)
  have hη:0≤η:=pow_nonneg (inv_nonneg.mpr hD.le) _
  have Hδ:δ/ψ≤D^25:=by
    rw [div_eq_mul_inv]
    exact (mul_le_mul hδ hψ (inv_nonneg.mpr hψ0.le) (by positivity)).trans_eq (by ring)
  have H1:(3*r)*(C.L*η)≤(3*D)*η:=by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_of_le_one_right (by norm_num) h.radius_hi) hL (Nat.cast_nonneg _) (by norm_num)) hη
  have H2:(δ/ψ)*(C.L*η)≤D^26*η:=by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul Hδ hL (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)) hη
  have H3:δ*(2*η)≤(2*D^20)*η:=by
    rw [←mul_assoc,mul_comm δ 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num)) hη
  have H4a:2*r*ψ≤2:=by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) ((mul_le_of_le_one_right hr.le hψ1).trans h.radius_hi)
  have H4:(2*r*ψ)*η≤2*η:=mul_le_mul_of_nonneg_right H4a hη
  have hD26:D≤D^26:=by simpa only [pow_one] using pow_le_pow_right₀ hD1 (by decide:1≤26)
  have h4:4≤D^2:=by nlinarith only [sq_nonneg (D-2),hD₂]
  have hAbs:4*D^26≤D^28:=calc
    _≤D^2*D^26:=mul_le_mul_of_nonneg_right h4 (by positivity)
    _=_:=by ring
  have eq:D^28*η=D⁻¹^n:=by dsimp only [η];rw [pow_add,inv_pow];field_simp
  constructor
  · refine (add_le_add H1 H2).trans ?_
    rw [←eq,←add_mul]
    refine mul_le_mul_of_nonneg_right ((show 3*D+D^26≤4*D^26 by linarith only [hD26]).trans hAbs) hη
  · refine (add_le_add H3 H4).trans ?_
    rw [←eq,←add_mul]
    have h20:D^20≤D^26:=pow_le_pow_right₀ hD1 (by decide)
    have h1:1≤D^26:=one_le_pow₀ hD1
    exact mul_le_mul_of_nonneg_right ((show 2*D^20+2≤4*D^26 by linarith only [h20,h1]).trans hAbs) hη

/-- Literal vertical row budget, including the endpoint G₁ needed
for the off-tree visit comparison. -/
theorem grow (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) {u c:ℝ}
    (hu:u∈Icc (0:ℝ) 1) (hc:c∈Icc (0:ℝ) 1):
    (∑j:Cube C.p,|thetaG C.p r δ R C.L u c j|)≤(base C)^40:=by
  let D:=base C
  obtain ⟨hr,hR,hD₂,_,_,_,hδ,_,_,_,_,_⟩:=VisitGaussianOffTreeFitScale.budget C
    h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  have hδ0:0≤δ:=(by norm_num:(0:ℝ)≤1/2).trans h.speed
  have hD1:1≤D:=(by norm_num:(1:ℝ)≤2).trans hD₂
  have hD0:0≤D:=zero_le_one.trans hD1
  have hD20:1≤D^20:=one_le_pow₀ hD1
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (zero_lt_one.trans_le C.pars.2.2)
  let M:ℝ:=↑(2^C.p:ℕ)
  have hm:1≤M:=by dsimp only [M];exact_mod_cast Nat.one_le_pow C.p 2 (by decide)
  have hs:1≤Real.sqrt M:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm
  have hψ:R^2/(C.L:ℝ)≤1:=by
    apply (div_le_one hLn).2
    exact (pow_le_one₀ hR.le (h.ratio_hi.trans (by norm_num)) (n:=2)).trans
      (by exact_mod_cast C.pars.2.2)
  have hh:r*(R^2/(C.L:ℝ))≤1:=(mul_le_of_le_one_right hr.le hψ).trans h.radius_hi
  have A:16/M≤16:=div_le_self (by norm_num) hm
  have B:16/Real.sqrt M≤16:=div_le_self (by norm_num) hs
  have hnorm:normRow (thetaG C.p r δ R C.L u c)≤32*D^20:=by
    refine (ColdStartV13.VisitCoefficients.thetaG_bound hr.le hδ0 hLn hu hc).trans ?_
    have ha:=mul_le_mul hδ A (by positivity) (by positivity)
    have hb:=mul_le_mul hh B (by positivity) (by norm_num)
    exact (add_le_add ha hb).trans (by linarith only [hD20])
  have h32:32≤D^5:=by
    simpa only [show (2:ℝ)^5=32 by norm_num] using pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hD₂ 5
  have hPoint(j:Cube C.p):|thetaG C.p r δ R C.L u c j|≤D^25:=
    ((abs_coordinate_le_row _ j).trans hnorm).trans
      ((mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq (by ring))
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hq2,_,_,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  change 0<C.q at hq
  change C.q≤1/2 at hq2
  have hq1:C.q≤1:=hq2.trans (by norm_num)
  have hqD:C.q⁻¹≤D:=by
    have hε:C.q^(C.k/4)=D⁻¹:=Precision.ε₀_dyadic C.k16 rfl
    have hs:D⁻¹≤C.q:=by
      rw [←hε]
      simpa using pow_le_pow_of_le_one hq.le hq1 (show 1≤C.k/4 by have:=C.k16;omega)
    simpa using (inv_le_inv₀ hq (inv_pos.mpr ((by norm_num:(0:ℝ)<2).trans_le hD₂))).2 hs
  have hn:1≤112/C.q^4:=(le_div_iff₀ (pow_pos hq _)).2 (by
    linarith only [pow_le_one₀ hq.le hq1 (n:=4)])
  have h896:896≤D^10:=
    (by norm_num:(896:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) hD₂ _)
  have hCard:(Fintype.card (Cube C.p):ℝ)≤D^15:=calc
    _≤rowBound C.p C.q:=le_mul_of_one_le_right (Nat.cast_nonneg _) hn
    _≤896*(C.q⁻¹)^5:=(actual_velocity_prefactors h90 C.k16 rfl C.cut).2.2
    _≤D^10*D^5:=mul_le_mul h896 (pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hqD _) (by positivity) (by positivity)
    _=_:=by ring
  calc _≤∑_j:Cube C.p,D^25:=sum_le_sum (fun j _=>hPoint j)
       _=(Fintype.card (Cube C.p):ℝ)*D^25:=by simp
       _≤D^15*D^25:=mul_le_mul_of_nonneg_right hCard (pow_nonneg hD0 _)
       _=_:=by ring
end
end ColdStartV13.VisitGaussianOffTreeReadRates

#print axioms ColdStartV13.VisitGaussianOffTreeReadRates.stencils
#print axioms ColdStartV13.VisitGaussianOffTreeReadRates.grow
