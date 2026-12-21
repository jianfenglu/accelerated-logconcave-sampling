
import ColdStartV13.VisitGaussianPhysicalStencilCore
import ColdStartV13.VisitCoefficientGlobalGaussianOrbit
import ColdStartV13.VisitCoefficientFreshOrbitUnique
namespace ColdStartV13.VisitCoefficientDerivativeFixture
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.GainSkewScalar
open ColdStartV13.VisitArrayConditioning ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.QuadratureTensor
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.VisitGaussianGradedPrimitive
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientFreshOrbitUnique
open ColdStartV13.VisitCoefficientZeroSkewOrbit
open scoped ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def R (C:Data d):ℝ:=C.q^2
def s (C:Data d):ℝ:=endpoint (R C)
def tube (C:Data d):ℝ:=(s C+1)/2
def tiltRadius (C:Data d):ℝ:=(1-s C)/16

theorem geo (C:Data d):
    0<s C ∧ s C<1 ∧ s C<tube C ∧ 0<tiltRadius C ∧
    (∀v∈unit,time C.p (R C) v∈Icc (0:ℝ) (s C)) ∧
    time C.p (R C) 1=s C ∧
    ∀z∈unit,tilt (R C) C.L z∈Ioo (-(tube C)) (tube C) ∧ |tilt (R C) C.L z|≤tiltRadius C :=by
  have hR:0<R C:=sq_pos_of_pos C.frame.q_pos
  have hR1:R C≤1/2:=C.frame.q_ceil
  obtain ⟨hs,hs1,_⟩:=local_clock_gain hR hR1
  change 0<s C at hs
  change s C<1 at hs1
  have hR2:0≤1-(R C)^2:=by nlinarith only [pow_le_one₀ hR.le (hR1.trans (by norm_num)) (n:=2)]
  have hS:(s C)^2=1-(R C)^2:=sq_sqrt hR2
  have hb:s C<tube C:=by unfold tube;linarith only [hs1]
  have he:0<tiltRadius C:=by unfold tiltRadius;linarith only [hs1]
  refine ⟨hs,hs1,hb,he,(fun v hv=>time_bounds C.p (R C) hv.1 hv.2),time_one _ _,?_⟩
  intro z hz
  have hL0:32≤C.L:=by
    change 32≤C.k^2*C.p
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left C.k16 2) C.p1
    omega
  have hL:(32:ℝ)≤C.L:=by exact_mod_cast hL0
  have ht:=tilt_abs (R₀:=R C) (show 0<(C.L:ℝ) by linarith only [hL]) hz.1 hz.2
  have hε:(R C)^2/(C.L:ℝ)≤tiltRadius C:=calc
    _≤(R C)^2/32:=div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hL
    _≤_:=by unfold tiltRadius;nlinarith only [hS,sq_nonneg (1-s C)]
  have hez:=ht.trans hε
  have hei:tiltRadius C<tube C:=by unfold tiltRadius tube;linarith only [hs]
  exact ⟨abs_lt.mp (hez.trans_lt hei),hez⟩

def F (C:Data d):E→ℝ:=scaledPotential C.U C.a
def force (C:Data d):ℝ→E→E:=meanForce (gibbs (F C)) (F C)
def K (C:Data d) (A:ℝ→ℝ→E→E→E) (x w g:E):E:=fderiv ℝ (fun y=>A (s C) 0 y w) x g
def H (C:Data d) (r:ℝ) (x:E) (φ:E≃E) (w:E):E:=
  force C r x-axisForce (gibbs (F C)) (F C) r x (s C) (φ w)
def vec (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (x:E) (φ:E≃E) (y:Z):Z:=
  (1/2:ℝ) • (-(fderiv ℝ φ.symm (φ y.1) (K C A x y.1 y.2)),H C r x φ y.1)

theorem field (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r A φ Ψ) (x:E):
    vec C r A x (φ x)=velocity C x hr hr1:=by
  have hh:=VisitCoefficientArbitraryOrbit.scalar C r A φ Ψ HG
  have he:=ref_eq C hr hr1 x (fun p k=>A k 0 p.1 p.2) (φ x) hh (HG.2.2.1 x)
  funext y
  simpa only [refV,vec,K,H,force,F,s,R,neg_apply,ContinuousLinearMap.comp_apply] using congrFun he y

theorem known (C:Data d) {r:ℝ} (hr:0<r)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r A φ Ψ)
    (hA:ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-(tube C)) (tube C) ×ˢ univ))
    (hP:∀t∈Ioo (-(tube C)) (tube C),∀θ,|θ|≤tiltRadius C→0<1-t^2-θ^2)
    (hEven:∀t∈Icc (0:ℝ) (s C),∀θ x w,A t (-θ) x w=A t θ x w)
    (hφ:∀x,ContDiff ℝ 1 (φ x)) (x:E):
    (∀v∈unit,∀c∈unit,∀y:Z,(v,c,y)∈domain C.p (R C) C.L (tube C)) ∧
    Continuous (fun y:Z=>K C A x y.1 y.2) ∧ Continuous (H C r x (φ x)) ∧
    (∀u∈unit,∀z,HasDerivAt (fun t=>Ψ x t z) (vec C r A x (φ x) (Ψ x u z)) u) ∧
    (∀y:Z,(∫v in (0:ℝ)..1,gradeWeight C.p (R C) v • row A (force C) C.p r (R C) C.L x (v,1/2,y))=r⁻¹ • (y.1-φ x y.1)) ∧
    (∀y:Z,(∫v in (0:ℝ)..1,gradeWeight C.p (R C) v • tiltSlope A (force C) C.p r (R C) C.L x (v,1/2,y))=
      ((R C)^2/(C.L:ℝ)) • K C A x y.1 y.2) ∧
    ∀y:Z,row A (force C) C.p r (R C) C.L x (0,1/2,y)-row A (force C) C.p r (R C) C.L x (1,1/2,y)=H C r x (φ x) y.1 :=by
  obtain ⟨hs,hs1,hb,he,hT,hT1,hZ⟩:=geo C
  have hf:ContDiffOn ℝ 1 (Function.uncurry (force C)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  have mid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hxφ(w:E):φ x w=A (s C) 0 x w:=HG.2.2.1 x w
  have hit(v)(hv:v∈unit):time C.p (R C) v∈Ioo (-(tube C)) (tube C):=
     ⟨by unfold tube;linarith only [hs,(hT v hv).1],(hT v hv).2.trans_lt hb⟩
  refine ⟨?_,VisitGaussianPhysicalStencilPrice.center_column_cont A hs hb hA x,?_,?_,?_,?_,?_⟩
  · intro v hv c hc y
    exact ⟨hit v hv,(hZ c hc).1,hP _ (hit v hv) _ (hZ c hc).2⟩
  · have hW:Continuous (fun w:E=>x+(r*s C) • φ x w):=by
      rw [show (fun w:E=>x+(r*s C) • φ x w)=(fun _=>x)+(r*s C) • (φ x:E→E) from rfl]
      exact continuous_const.add ((hφ x).continuous.const_smul _)
    have hρ:0<1-(s C)^2:=by nlinarith only [hs,hs1,mul_pos (sub_pos.mpr hs1) (show 0<1+s C by linarith only [hs])]
    let path:=fun w:E=>(r*sqrt (1-(s C)^2),x+(r*s C) • φ x w)
    have hp:Continuous path:=continuous_const.prodMk hW
    have hTo:MapsTo path univ (Ioi (0:ℝ) ×ˢ (univ:Set E)):=fun _ _=>⟨mul_pos hr (sqrt_pos.mpr hρ),mem_univ _⟩
    have hC:Continuous ((Function.uncurry (force C)) ∘ path):=continuousOn_univ.1 (hf.continuousOn.comp hp.continuousOn hTo)
    change Continuous ((fun _=>force C r x)-(Function.uncurry (force C) ∘ path))
    exact continuous_const.sub hC
  · intro u hu z
    simpa only [vec,K,H,force,F,s,R,neg_apply,ContinuousLinearMap.comp_apply] using ((HG.2.2.2 x).2 u hu).2 z
  · intro y
    have e:=transport A (force C) C.p hr hb HG.1 HG.2.1 hT hf.continuousOn hP hA x y.1 y.2 1 (by norm_num [unit]) (1/2) (hZ _ mid).2
    simpa only [VisitGaussianGradedPrimitive.D,row,tilt,sub_self,mul_zero,hT1,orderedRead,shiftedCenter,zero_smul,add_zero,←hxφ] using e
  · intro y
    exact midpoint A (force C) C.p hr hs hb he HG.1 HG.2.1 hT hT1 hf hP hA hEven
      (fun z hz=>(hZ z hz).1) (fun z hz=>(hZ z hz).2) x y.1 y.2
  · intro y
    simp only [row,time_zero,hT1,tilt,sub_self,mul_zero,orderedForce,orderedRead,shiftedCenter,
      zero_smul,add_zero,zero_pow (by decide:2≠0),sub_zero,sqrt_one,mul_one,←hxφ,H,axisForce,force]
end
end ColdStartV13.VisitCoefficientDerivativeFixture
#print axioms ColdStartV13.VisitCoefficientDerivativeFixture.geo
#print axioms ColdStartV13.VisitCoefficientDerivativeFixture.field
#print axioms ColdStartV13.VisitCoefficientDerivativeFixture.known

