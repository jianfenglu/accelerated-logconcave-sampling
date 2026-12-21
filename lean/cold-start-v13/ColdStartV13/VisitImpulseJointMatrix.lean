import ColdStartV13.VisitCoefficientZeroSkewOrbit
import ColdStartV13.VisitFreshPhysicalSkewCaps

/-! The actual joint M(x,W) is globally smooth in both the physical
center and W. Its uniform operator bound and the velocity's uniform
linear growth are on the same canonical orbit. -/
namespace ColdStartV13.VisitImpulseJointMatrix
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.VisitCoefficientOrbitMatrix ColdStartV13.VisitFreshSkewOrbit
open ColdStartV13.ClockActualAxisReadout ColdStartV13.ClockAxisInverseSmooth
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.GainSkewScalar
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)

theorem small (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    let b:=endpoint (C.q^2)
    0<b ∧ b<1 ∧ C.a*(r*b)^2≤1/8 := by
  intro b
  have hG:=gain_range C
  have hb:0<b:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) hG.1
  have hA:90≤C.A:=by have:=C.hA;omega
  have hq: C.q≤1/2 := (ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1.trans (by norm_num)
  have ha: C.a≤1/8 := by
    change C.q^C.A≤1/8
    calc
      _≤C.q^3:=pow_le_pow_of_le_one C.frame.q_pos.le (hq.trans (by norm_num)) (by omega)
      _≤(1/2:ℝ)^3:=pow_le_pow_left₀ C.frame.q_pos.le hq 3
      _=_:=by norm_num
  exact ⟨hb,hG.2,(mul_le_of_le_one_right C.pars.1.le (pow_le_one₀
    (mul_nonneg hr.le hb.le) ((mul_le_of_le_one_right hr.le hG.2.le).trans hr1))).trans ha⟩

theorem smooth (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    ContDiff ℝ ω (fun z:E×E=>matV C z.1 hr hr1 z.2) := by
  let b:=endpoint (C.q^2)
  let A:=fun z:E×E=>flow C hr hr1 z b
  obtain ⟨hb,hb1,hs⟩:=small C hr hr1
  have hF:ODE C r b (flow C hr hr1):=genuine C hr hr1
  have hA:ContDiff ℝ ω A:=actual_axis_solution_endpoint_smooth C.hk C.pars.1 hr hr1
    C.hU C.hsc C.hlip C.x₀ C.hmode hb hb1 hs (flow C hr hr1) hF
  apply mat_smooth A hA
  intro x
  obtain ⟨S,φ,hφ,hS,hφC,_,_,_⟩:=physical_orbit C.hk C.pars.1 hr hr1
    C.hU C.hsc C.hlip C.x₀ C.hmode hb hb1 x (1/2)
  have he:=agree C hr hr1 hb hb1 S (flow C hr hr1) hS hF b (right_mem_Icc.mpr hb.le)
  have hφA:∀ w,φ w=A (x,w):=fun w=>(hφ w).trans (congrFun he (x,w))
  have hphiSmooth:ContDiff ℝ ∞ φ:=by
    rw [show (⇑φ:E→E)=fun w=>A (x,w) from funext hφA]
    exact (hA.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hi:=actual_axis_inverse_smooth C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀
    C.hmode hb hb1 (flow C hr hr1) hF x φ hφA hphiSmooth
  exact ⟨φ,hφA,hφC.differentiable (by norm_num),hi.differentiable (by simp)⟩

theorem bounded (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x w:E) :
    let b:=endpoint (C.q^2)
    ‖matV C x hr hr1 w‖≤Real.exp (C.a*r^2*b)*(r*C.a*b) := by
  intro b
  obtain ⟨hb,hb1,_⟩:=small C hr hr1
  obtain ⟨S,φ,hφ,hS,_,_,_,_⟩:=physical_orbit C.hk C.pars.1 hr hr1 C.hU C.hsc
    C.hlip C.x₀ C.hmode hb hb1 x (1/2)
  rw [(read C hr hr1 x S hS φ hφ).1 w]
  exact (VisitFreshSkewBounds.native C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀
    C.hmode hb hb1 S hS x φ hφ).1 w

theorem growth (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (w:E×E) :
    let b:=endpoint (C.q^2)
    ‖velocity C x hr hr1 w‖≤
      VisitFreshPhysicalSkewCaps.fieldPrice d C.a r b (1/2)*(1+‖w‖) := by
  intro b
  obtain ⟨hb,hb1,hsmall⟩:=small C hr hr1
  obtain ⟨S,φ,hφ,hS,_,_,hV,_,_⟩:=VisitFreshPhysicalSkewCaps.actual C.hk C.pars.1 hr hr1
    (by norm_num:(0:ℝ)<1/2) C.hU C.hsc C.hlip C.x₀ C.hmode hb hb1 hsmall x
  obtain ⟨hM,hR⟩:=read C hr hr1 x S hS φ hφ
  simpa only [velocity,driftV,hM,hR] using hV w

end
end ColdStartV13.VisitImpulseJointMatrix
#print axioms ColdStartV13.VisitImpulseJointMatrix.smooth
#print axioms ColdStartV13.VisitImpulseJointMatrix.bounded
#print axioms ColdStartV13.VisitImpulseJointMatrix.growth
