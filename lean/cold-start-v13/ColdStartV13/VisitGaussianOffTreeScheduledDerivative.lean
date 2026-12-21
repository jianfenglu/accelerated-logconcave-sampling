import ColdStartV13.VisitGaussianOffTreeRawStencils
import ColdStartV13.VisitGaussianOffTreePhysicalDerivativePrice
import ColdStartV13.VisitGaussianOffTreeReadRates

namespace ColdStartV13.VisitGaussianOffTreeScheduledDerivative
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianPhysicalStencilPrice ColdStartV13.VisitGaussianJointStencilChart
open ColdStartV13.VisitGaussianOffTreeClockRenderer (rate)
open ColdStartV13.VisitGaussianOffTreeRawStencils (sampled)
open ColdStartV13.VisitGaussianOffTreeSolve (Valid)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientDerivativeFixture (force)
open ColdStartV13.VisitRMS
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def err (C:Data d) (r R δ:ℝ) (A:ℝ→ℝ→E→E→E) (φ:E≃E) (Ψ:ℝ→Z→Z) (x:E)
    (u:ℝ) (b term:Bool) (z:Z):E:=
  (∑j,rate C.p r R C.L δ u b term j • sampled C r R x A Ψ j z)-
    fderiv ℝ (VisitFreshSignedEndpoint.read φ b term) (Ψ u z)
      (VisitCoefficientLightOrbitUnique.vector C.U C.a r (endpoint R) x δ
        (fun y t=>A t 0 y.1 y.2) φ (Ψ u z))

set_option maxHeartbeats 850000 in
theorem actual (C:Data d) (n:ℕ) (hA₀:8040≤C.A) (hAB:2*(2*(n+28)+3)+1≤C.A)
    {r R δ:ℝ} (h:Valid C r R δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ)
    (x:E):
    let s:=endpoint R
    let b:=(s+1)/2
    let e:=(1-s)/16
    (ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-b) b ×ˢ univ)) →
    (∀t∈Icc (0:ℝ) s,∀θ x w,A t (-θ) x w=A t θ x w) →
    (∀t∈Ioo (-b) b,∀θ,|θ|≤e→0<1-t^2-θ^2) →
    (ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm)) →
    ∀u∈unit,∀b term:Bool,MemLp (err C r R δ A (φ x) (Ψ x) x u b term) 2 Γ ∧
      rms Γ (err C r R δ A (φ x) (Ψ x) x u b term)≤(base C)⁻¹^n:=by
  intro s b e hA hEven hPos hφ u hu vert term
  let ψ:=R^2/(C.L:ℝ)
  let η:=(base C)⁻¹^(n+28)
  obtain ⟨hr,hR,hD,_,_,_,_,_,_,hα,_,_⟩:=VisitGaussianOffTreeFitScale.budget C
    h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
  have hL:32≤C.L:=by
    change 32≤C.k^2*C.p
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left C.k16 2) C.p1
    omega
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (show 0<C.L by omega)
  have hψ:0<ψ:=div_pos (sq_pos_of_pos hR) hLn
  have hη:0≤η:=pow_nonneg (inv_nonneg.mpr ((by norm_num:(0:ℝ)≤2).trans hD)) _
  have hδ:0≤δ:=(by norm_num:(0:ℝ)≤1/2).trans h.speed
  obtain ⟨hs,hs1,hsSq,he,hGeo⟩:=VisitGaussianPhysicalCubeGeometry.actual C.p C.L hR h.ratio_hi hL
  have hb:s<b:=by dsimp only [b];linarith only [hs1]
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hT(t:ℝ)(ht:t∈unit):time C.p R t∈Icc (0:ℝ) s:=time_bounds C.p R ht.1 ht.2
  have hZ(t:ℝ)(ht:t∈unit):tilt R C.L t∈Ioo (-b) b ∧ |tilt R C.L t|≤e:=
    ⟨(hGeo 0 h0 t ht).2.2.1,(hGeo 0 h0 t ht).2.2.2.1⟩
  have hm(t:ℝ)(ht:t∈unit):MeasurePreserving (Ψ x t) Γ Γ:=((HG.2.2.2 x).2 t ht).1
  have hB:2*(2*((n+20)+8)+3)+1≤C.A:=by simpa only [Nat.add_assoc,show 20+8=28 by decide] using hAB
  have HC:=VisitGaussianOffTreeCubePrice.actual C (n+20) hA₀ hB h.radius h.radius_hi h.speed h.scale h.ratio h.ratio_hi
    A (φ x) (Ψ x) x HG.1 HG.2.1 hA (HG.2.2.1 x) (HG.2.2.2 x).1 hm
    (fun t ht=>((HG.2.2.2 x).2 t ht).2)
  let f:=force C
  let K:=fun w g:E=>fderiv ℝ (fun y=>A s 0 y w) x g
  let H:=fun w:E=>f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • φ x w)
  have hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  have hK:Continuous (fun z:Z=>K z.1 z.2):=center_column_cont A hs hb hA x
  have hH:Continuous H:=by
    have hW:Continuous (fun w:E=>x+(r*s) • φ x w):=by
      rw [show (fun w:E=>x+(r*s) • φ x w)=(fun _=>x)+(r*s) • (φ x:E→E) from rfl]
      exact continuous_const.add (hφ.1.continuous.const_smul _)
    have hρ:0<1-s^2:=by rw [hsSq];nlinarith only [sq_pos_of_pos hR]
    let path:=fun w:E=>(r*Real.sqrt (1-s^2),x+(r*s) • φ x w)
    have hp:Continuous path:=continuous_const.prodMk hW
    have hTo:MapsTo path univ (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
      fun _ _=>⟨mul_pos hr (Real.sqrt_pos.mpr hρ),mem_univ _⟩
    have hC:Continuous ((Function.uncurry f) ∘ path):=continuousOn_univ.1 (hf.continuousOn.comp hp.continuousOn hTo)
    exact continuous_const.sub hC
  have hvΨ(t:ℝ)(ht:t∈unit)(z:Z):HasDerivAt (fun v=>Ψ x v z)
      (let y:=Ψ x t z;δ • (-(fderiv ℝ (φ x).symm (φ x y.1) (K y.1 y.2)),H y.1)) t:=by
    simpa only [VisitCoefficientLightOrbitUnique.vector,K,H,f,force,VisitCoefficientDerivativeFixture.F,
      axisForce,neg_apply,ContinuousLinearMap.comp_apply] using ((HG.2.2.2 x).2 t ht).2 z
  have hP₀(y:Z):(∫v in (0:ℝ)..1,gradeWeight C.p R v • row A f C.p r R C.L x (v,1/2,y))=
      r⁻¹ • (y.1-φ x y.1):=by
    have eq:=VisitGaussianGradedPrimitive.transport A f C.p hr hb HG.1 HG.2.1 hT
      hf.continuousOn hPos hA x y.1 y.2 1 (by norm_num [unit]) (1/2) (hZ _ hmid).2
    simpa only [VisitGaussianGradedPrimitive.D,row,tilt,sub_self,mul_zero,time_one,orderedRead,
      shiftedCenter,zero_smul,add_zero,←HG.2.2.1 x] using eq
  have hS(y:Z):(∫v in (0:ℝ)..1,gradeWeight C.p R v • tiltSlope A f C.p r R C.L x (v,1/2,y))=ψ • K y.1 y.2:=
    midpoint A f C.p hr hs hb he HG.1 HG.2.1 hT (time_one _ _) hf hPos hA
      hEven (fun z hz=>(hZ z hz).1) (fun z hz=>(hZ z hz).2) x y.1 y.2
  have hF(y:Z):row A f C.p r R C.L x (0,1/2,y)-row A f C.p r R C.L x (1,1/2,y)=H y.1:=by
    simp only [row,time_zero,time_one,tilt,sub_self,mul_zero,orderedForce,orderedRead,shiftedCenter,
      zero_smul,add_zero,zero_pow (by decide:2≠0),sub_zero,Real.sqrt_one,mul_one,←HG.2.2.1 x,H,s]
  have hDom(v:ℝ)(hv:v∈unit)(c:ℝ)(hc:c∈unit)(y:Z):(v,c,y)∈domain C.p R C.L b:=
    ⟨(hGeo v hv c hc).2.1,(hZ c hc).1,hPos _ (hGeo v hv c hc).2.1 _ (hZ c hc).2⟩
  have Hprice:=VisitGaussianOffTreePhysicalDerivativePrice.actual Γ A f x C.p C.p1 hR.le hδ hr hLn.le
    hψ hη hη hα hu hf hA hDom (φ x) hφ.1 hφ.2 K hK H hH (Ψ x)
    (fun t ht=>(hm t ht).measurable) hvΨ hP₀ hS hF
    (fun v hv=>(HC.1 u hu v hv (1/2) hmid))
    (HC.2.1 u hu) (HC.2.2 u hu) vert term
  have HA:=VisitGaussianOffTreeReadRates.stencils C h n
  refine ⟨Hprice.1,Hprice.2.trans ?_⟩
  cases vert
  · change (if term then 0 else r*C.L*η)+(δ/ψ)*C.L*η≤(base C)⁻¹^n
    have hh:0≤r*C.L*η:=by positivity
    have H₀:(if term then (0:ℝ) else r*C.L*η)≤r*C.L*η:=by
      cases term
      · exact le_rfl
      · exact hh
    have Habs:(3*r)*(C.L*η)+(δ/ψ)*(C.L*η)≤(base C)⁻¹^n:=HA.1
    exact (add_le_add H₀ le_rfl).trans (by nlinarith only [Habs,hh])
  · change δ*(η+η)≤(base C)⁻¹^n
    nlinarith only [HA.2,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤2) hr.le) hψ.le) hη]
end
end ColdStartV13.VisitGaussianOffTreeScheduledDerivative

#print axioms ColdStartV13.VisitGaussianOffTreeScheduledDerivative.actual
