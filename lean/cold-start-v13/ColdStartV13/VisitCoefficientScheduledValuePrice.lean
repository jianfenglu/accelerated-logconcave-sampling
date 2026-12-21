
import ColdStartV13.VisitCoefficientScheduledRawDerivative
import ColdStartV13.VisitCoefficientNativeValueRows
import ColdStartV13.VisitGaussianExactStencilTransfer
import ColdStartV13.VisitGaussianPhysicalStencilRegularity
namespace ColdStartV13.VisitCoefficientScheduledValuePrice
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainActualForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.VisitCoefficients ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.VisitCoefficientDerivativeFixture
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientNativeValueRows ColdStartV13.VisitCoefficientScheduledRawDerivative
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

set_option maxHeartbeats 600000 in
theorem price (C:Data d) {r:ℝ} (hr:0<r)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r A φ Ψ)
    (hA:ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-(tube C)) (tube C) ×ˢ univ))
    (hP:∀t∈Ioo (-(tube C)) (tube C),∀θ,|θ|≤tiltRadius C→0<1-t^2-θ^2)
    (hEven:∀t∈Icc (0:ℝ) (s C),∀θ x w,A t (-θ) x w=A t θ x w)
    (hφ:∀x,ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm)) (x:E)
    {BV BS:ℝ} (hBV:0≤BV) (hBS:0≤BS):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let F:=Frows C r A (Ψ x) x
    let M:=fun t v c=>VisitCoefficientRawRatePieces.Qval C.p F t v c-F t v c
    let S:=fun t v=>VisitCoefficientRawRatePieces.Qtilt C.p F t v-DZ C r A (Ψ x) x t v
    let ψ:=(R C)^2/(C.L:ℝ)
    (∀t∈unit,∀v∈unit,∀c∈unit,MemLp (M t v c) 2 Γ ∧ rms Γ (M t v c)≤BV)→
    (∀t∈unit,∀v∈unit,MemLp (S t v) 2 Γ ∧ rms Γ (S t v)≤BS)→
    ∀t∈unit,∀v∈unit,∀c∈unit,
      (MemLp (werr C r x (Ψ x) A t v c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A t v c)≤(3*r)*(C.L*BV)+((1/2:ℝ)/ψ)*(C.L*BS)) ∧
      (MemLp (G C r x (Ψ x) A t c) 2 Γ ∧ rms Γ (G C r x (Ψ x) A t c)≤(1/2:ℝ)*(2*BV)+(2*r*ψ)*BV) :=by
  intro Γ F M S ψ HM HS
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,_,_,hL,hα,_,_⟩:=scheduled_row_inputs h90 C.k16 rfl C.cut
  have hψ:0<ψ:=div_pos (pow_pos (sq_pos_of_pos C.frame.q_pos) 2) (lt_of_lt_of_le (by norm_num) hL)
  obtain ⟨hs,_,hb,he,hT,hT1,hZ⟩:=geo C
  have hf:ContDiffOn ℝ 1 (Function.uncurry (force C)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  obtain ⟨hd,hK,hH,hΨ,hJ,hθ,hF⟩:=known C hr A φ Ψ HG hA hP hEven (fun y=>(hφ y).1) x
  have hmΨ(t:ℝ)(ht:t∈unit):Measurable (Ψ x t):=((HG.2.2.2 x).2 t ht).1.measurable
  have hΨc(z:Z):ContinuousOn (fun t=>Ψ x t z) unit:=HasDerivAt.continuousOn (fun t ht=>hΨ t ht z)
  obtain ⟨hM,hS,hMc,hMt,hMa,hSc⟩:=VisitGaussianPhysicalStencilRegularity.actual A (force C) C.p (2^C.p) hr hs hb hT hf hP hA
    (fun c hc=>(hZ c hc).1) (fun c hc=>(hZ c hc).2) (Ψ x) x hmΨ hΨc
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have hq(y w g:E):ContinuousOn (fun c=>orderedForce A (force C) r y w g 0 (tilt (R C) C.L c)) unit:=by
    let map:=fun c:ℝ=>((0:ℝ),c,w,g)
    have hm:Continuous map:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hh:ContinuousOn (fun c=>row A (force C) C.p r (R C) C.L y (map c)) unit:=
      (row_c1 A (force C) C.p (R:=R C) (L:=C.L) hr y hf hA).continuousOn.comp hm.continuousOn (fun c hc=>hd 0 h0 c hc (w,g))
    simpa only [row,map,time_zero] using hh
  intro t ht v hv c hc
  have rew(z:Z):=VisitGaussianPhysicalStencilRewrite.actual A (force C) C.p hr hs hb he hψ
    HG.1 HG.2.1 hT hT1 hf.continuousOn hP hA (fun c hc=>(hZ c hc).1) (fun c hc=>(hZ c hc).2)
    hq (φ x) (hφ x).1 (hφ x).2 (Ψ x) (HG.2.2.2 x).1 x (HG.2.2.1 x)
    (K C A x) hK (H C r x (φ x)) hH (fun _=>rfl) hΨ (DZ C r A (Ψ x) x)
    (fun s _ z=>hθ (Ψ x s z)) t v c ht hv hc z
  apply VisitGaussianExactStencilTransfer.actual Γ C.p F (DZ C r A (Ψ x) x)
    (by positivity) hr.le (show 0≤(1/2:ℝ) by norm_num) hψ hBV hBS hα HM HS hM hS hMc hMt hMa hSc t ht v hv c hc
    Prod.fst Prod.snd
    (fun z=>orderedRead A r x (Ψ x t z).1 (Ψ x t z).2 (time C.p (R C) v) (tilt (R C) C.L c))
    (fun z=>A (tilt (R C) C.L c) 0 x (Ψ x t z).2)
    (fun z=>(rew z).1) (fun z=>(rew z).2)
end
end ColdStartV13.VisitCoefficientScheduledValuePrice
#print axioms ColdStartV13.VisitCoefficientScheduledValuePrice.price

