import ColdStartV13.VisitGaussianOffTreeCubePrice
import ColdStartV13.VisitGaussianOffTreeOrbit

namespace ColdStartV13.VisitGaussianOffTreeRawStencils
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.GainActualForwardClock ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianPhysicalStencilPrice ColdStartV13.VisitGaussianJointStencilChart
open ColdStartV13.VisitCoefficientDerivativeFixture (force)
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def sampled (C:Data d) (r R:ℝ) (x:E) (A:ℝ→ℝ→E→E→E)
    (Ψ:ℝ→Z→Z) (j:Cube C.p) (z:Z):E:=
  let y:=Ψ (node ((2^C.p)^2) j.1) z
  orderedForce A (force C) r x y.1 y.2 (tAt C.p R j) (θAt C.p R C.L j)

def W (C:Data d) (r R δ:ℝ) (x:E) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (u v c:ℝ) (z:Z):E:=
  let y:=Ψ u z
  z.1+(∑j,thetaW C.p r δ R C.L u v c j • sampled C r R x A Ψ j z)-
    orderedRead A r x y.1 y.2 (time C.p R v) (tilt R C.L c)

def G (C:Data d) (r R δ:ℝ) (x:E) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (u c:ℝ) (z:Z):E:=
  let y:=Ψ u z
  z.2+(∑j,thetaG C.p r δ R C.L u c j • sampled C r R x A Ψ j z)-
    A (tilt R C.L c) 0 x y.2

set_option maxHeartbeats 900000 in
theorem actual (C:Data d) (B:ℕ) (hA₀:8040≤C.A) (hAB:2*(2*(B+8)+3)+1≤C.A)
    {r R δ:ℝ} (hrK:C.q^C.k≤r) (hr1:r≤1) (hδ:1/2≤δ) (hτ:r*δ≤(C.q^16)⁻¹)
    (hRq:C.q^2≤R) (hR1:R≤1/2)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ)
    (x:E):
    let s:=endpoint R
    let b:=(s+1)/2
    let e:=(1-s)/16
    let ψ:=R^2/(C.L:ℝ)
    let η:=(VisitCoefficientPhysicalDyadic.base C)⁻¹^(B+8)
    (ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-b) b ×ˢ univ)) →
    (∀t∈Icc (0:ℝ) s,∀θ x w,A t (-θ) x w=A t θ x w) →
    (∀t∈Ioo (-b) b,∀θ,|θ|≤e→0<1-t^2-θ^2) →
    (ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm)) →
    ∀u∈unit,∀v∈unit,∀c∈unit,
      (MemLp (W C r R δ x A (Ψ x) u v c) 2 Γ ∧
       rms Γ (W C r R δ x A (Ψ x) u v c)≤(3*r)*(C.L*η)+(δ/ψ)*(C.L*η)) ∧
      (MemLp (G C r R δ x A (Ψ x) u c) 2 Γ ∧
       rms Γ (G C r R δ x A (Ψ x) u c)≤δ*(2*η)+(2*r*ψ)*η):=by
  intro s b e ψ η hA hEven hPos hφ u hu v hv c hc
  obtain ⟨hr,hR,hD,_,_,_,_,_,_,hα,_,_⟩:=
    VisitGaussianOffTreeFitScale.budget C hrK hr1 hδ hτ hRq hR1
  have hL:32≤C.L:=by
    change 32≤C.k^2*C.p
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left C.k16 2) C.p1
    omega
  have hLn:0<(C.L:ℝ):=by exact_mod_cast (show 0<C.L by omega)
  have hψ:0<ψ:=div_pos (sq_pos_of_pos hR) hLn
  have hη:0≤η:=pow_nonneg (inv_nonneg.mpr ((by norm_num:(0:ℝ)≤2).trans hD)) _
  obtain ⟨hs,hs1,hsSq,he,hGeo⟩:=VisitGaussianPhysicalCubeGeometry.actual C.p C.L hR hR1 hL
  have hb:s<b:=by dsimp only [b];linarith only [hs1]
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have hT(t:ℝ)(ht:t∈unit):time C.p R t∈Icc (0:ℝ) s:=time_bounds C.p R ht.1 ht.2
  have hZ(t:ℝ)(ht:t∈unit):tilt R C.L t∈Ioo (-b) b ∧ |tilt R C.L t|≤e:=
    ⟨(hGeo 0 h0 t ht).2.2.1,(hGeo 0 h0 t ht).2.2.2.1⟩
  have hm(t:ℝ)(ht:t∈unit):MeasurePreserving (Ψ x t) Γ Γ:=((HG.2.2.2 x).2 t ht).1
  have hD:=VisitGaussianOffTreeCubePrice.actual C B hA₀ hAB hrK hr1 hδ hτ hRq hR1
    A (φ x) (Ψ x) x HG.1 HG.2.1 hA (HG.2.2.1 x) (HG.2.2.2 x).1 hm
    (fun t ht=>((HG.2.2.2 x).2 t ht).2)
  let f:=force C
  let K:=fun w g:E=>fderiv ℝ (fun y=>A s 0 y w) x g
  let H:=fun w:E=>f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • φ x w)
  let F:=fun t a z y=>row A f C.p r R C.L x (a,z,Ψ x t y)
  let DZ:=fun t a y=>tiltSlope A f C.p r R C.L x (a,1/2,Ψ x t y)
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
  have hS(t:ℝ)(_ht:t∈unit)(z:Z):
      (∫v in (0:ℝ)..1,gradeWeight C.p R v • DZ t v z)=ψ • K (Ψ x t z).1 (Ψ x t z).2:=
    midpoint A f C.p hr hs hb he HG.1 HG.2.1 hT (time_one _ _) hf hPos hA hEven
      (fun z hz=>(hZ z hz).1) (fun z hz=>(hZ z hz).2) x (Ψ x t z).1 (Ψ x t z).2
  have hq(y w g:E):ContinuousOn (fun c=>orderedForce A f r y w g 0 (tilt R C.L c)) unit:=by
    let map:=fun c:ℝ=>((0:ℝ),c,w,g)
    have hm:Continuous map:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hh:ContinuousOn (fun c=>row A f C.p r R C.L y (map c)) unit:=
      (row_c1 A f C.p (R:=R) (L:=C.L) hr y hf hA).continuousOn.comp hm.continuousOn
        (fun c hc=>⟨(hGeo 0 h0 c hc).2.1,(hZ c hc).1,by
          have h:=(hGeo 0 h0 c hc).2.2.2.2.2.1;linarith only [h]⟩)
    simpa only [row,map,time_zero] using hh
  have hΨc(z:Z):ContinuousOn (fun t=>Ψ x t z) unit:=HasDerivAt.continuousOn
    (fun t ht=>hvΨ t ht z)
  obtain ⟨hM,hSlope,hMc,hMt,hMa,hSc⟩:=VisitGaussianPhysicalStencilRegularity.actual A f C.p (2^C.p)
    hr hs hb hT hf hPos hA (fun c hc=>(hZ c hc).1) (fun c hc=>(hZ c hc).2)
    (Ψ x) x (fun t ht=>(hm t ht).measurable) hΨc
  have rewrite(z:Z):=VisitGaussianPhysicalStencilRewrite.actual A f C.p hr hs hb he hψ
    HG.1 HG.2.1 hT (time_one _ _) hf.continuousOn hPos hA
    (fun c hc=>(hZ c hc).1) (fun c hc=>(hZ c hc).2)
    hq (φ x) hφ.1 hφ.2 (Ψ x) (HG.2.2.2 x).1 x (HG.2.2.1 x)
    K hK H hH (fun _=>rfl) hvΨ DZ hS u v c hu hv hc z
  exact VisitGaussianExactStencilTransfer.actual Γ C.p F DZ hLn.le hr.le
    ((by norm_num:(0:ℝ)≤1/2).trans hδ) hψ hη hη hα hD.1 hD.2.1
    hM hSlope hMc hMt hMa hSc u hu v hv c hc Prod.fst Prod.snd
    (fun z=>orderedRead A r x (Ψ x u z).1 (Ψ x u z).2 (time C.p R v) (tilt R C.L c))
    (fun z=>A (tilt R C.L c) 0 x (Ψ x u z).2)
    (fun z=>(rewrite z).1) (fun z=>(rewrite z).2)
end
end ColdStartV13.VisitGaussianOffTreeRawStencils

#print axioms ColdStartV13.VisitGaussianOffTreeRawStencils.actual
