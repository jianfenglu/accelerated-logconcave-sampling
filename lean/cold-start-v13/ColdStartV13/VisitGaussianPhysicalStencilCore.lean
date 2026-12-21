import ColdStartV13.VisitGaussianAnalyticStencil
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.Quadrature
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitShift
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
open ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianExactContinuousRows ColdStartV13.VisitGaussianLiteralClockCancel
open ColdStartV13.VisitGaussianGradedPrimitive
namespace ColdStartV13.VisitGaussianPhysicalStencilRewrite
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι

/- Attach the before/after cancellation to the literal learned-fit
stencils. The only slope input is an equality of the actual signed
physical derivative inside the true horizontal integral. -/
set_option maxHeartbeats 1700000 in
theorem actual (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b e s δ:ℝ}
    (hr:0<r) (_hs:0<s) (hb:s<b) (he:0<e) (hψ:0<R^2/L)
    (h₀:∀θ x w,A 0 θ x w=w)
    (hA:∀v∈Ioo (-b) b,∀θ,|θ|≤e→∀x w,HasDerivAt (fun u=>A u θ x w)
      ((-r) • f (r*Real.sqrt (1-v^2-θ^2)) (x+(r*v) • A v θ x w)) v)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s) (hT1:time p R 1=s)
    (hf:ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (hZ:∀z∈unit,tilt R L z∈Ioo (-b) b) (hZε:∀z∈unit,|tilt R L z|≤e)
    (hq:∀x w g:E,ContinuousOn (fun z=>orderedForce A f r x w g 0 (tilt R L z)) unit)
    (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (Ψ:ℝ→(E×E)→E×E) (hΨ₀:∀z,Ψ 0 z=z) (x:E) (hφA:∀w,φ w=A s 0 x w)
    (K:E→E→E) (hK:Continuous (fun p:E×E=>K p.1 p.2))
    (H:E→E) (hH:Continuous H) (hHf:∀w,H w=f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • φ w))
    (hΨ:∀u∈unit,∀z,HasDerivAt (fun t=>Ψ t z)
       (let w:=Ψ u z
        δ • (-(fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)),H w.1)) u)
    (Dθ:ℝ→ℝ→(E×E)→E)
    (hS:∀t∈unit,∀z,
      (∫x in (0:ℝ)..1,gradeWeight p R x • Dθ t x z)=(R^2/L) • K (Ψ t z).1 (Ψ t z).2)
    (u v c:ℝ) (hu:u∈unit) (hv:v∈unit) (hc:c∈unit) (z:E×E):
    let F:=fun t k b=>orderedForce A f r x (Ψ t z).1 (Ψ t z).2 (time p R k) (tilt R L b)
    let D:=fun t k b=>∫x in (0:ℝ)..k,gradeWeight p R x • F t x b
    let C:=fun t=>∫x in (0:ℝ)..1,gradeWeight p R x • Dθ t x z
    let S:=∫t in (0:ℝ)..u,C t
    let G:=∫t in (0:ℝ)..u,F t 0 (1/2)-F t 1 (1/2)
    let Z:=fun b=>∫t in (0:ℝ)..b,F u 0 t
    z.1+r • (D u 1 (1/2)-D 0 1 (1/2)-D u v c)-(δ/(R^2/L)) • S=
      orderedRead A r x (Ψ u z).1 (Ψ u z).2 (time p R v) (tilt R L c) ∧
    z.2+δ • G+(r*(R^2/L)) • (Z c-Z (1/2))=A (tilt R L c) 0 x (Ψ u z).2:=by
  intro F D C S G Z
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  have hz0:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hd(t k b:ℝ)(hk:k∈unit)(hbc:b∈unit):D t k b=r⁻¹ •
    ((Ψ t z).1-orderedRead A r x (Ψ t z).1 (Ψ t z).2 (time p R k) (tilt R L b)):=
    transport A f p hr hb h₀ hA hT hf hpos hAC x (Ψ t z).1 (Ψ t z).2 k hk b (hZε b hbc)
  have hD(t k b:ℝ)(_ht:t∈unit)(hk:k∈unit)(hbc:b∈unit):r • D t k b=
    (Ψ t z).1-orderedRead A r x (Ψ t z).1 (Ψ t z).2 (time p R k) (tilt R L b):=by
    rw [hd t k b hk hbc,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let W:=fun t z=>VisitGaussianGradedPrimitive.D A f p r R L x (Ψ t z).1 (Ψ t z).2 1 (1/2)
  let V:=fun t z=>∫x in (0:ℝ)..1,gradeWeight p R x • Dθ t x z
  have hW(t)(_ht:t∈unit)(z:E×E):W t z=r⁻¹ • ((Ψ t z).1-φ (Ψ t z).1):=by
    rw [show W t z=VisitGaussianGradedPrimitive.D A f p r R L x (Ψ t z).1 (Ψ t z).2 1 (1/2) from rfl,
      transport A f p hr hb h₀ hA hT hf hpos hAC x (Ψ t z).1 (Ψ t z).2 1 h1 (1/2) (hZε (1/2) hz0)]
    simp [hT1,tilt,orderedRead,GainAngleRead.shiftedCenter,hφA]
  have hg0(t):H (Ψ t z).1=F t 0 (1/2)-F t 1 (1/2):=by
    rw [hHf,hφA]
    simp [F,time_zero,hT1,tilt,orderedForce,GainAngleRead.shiftedCenter,orderedRead]
  have hh:=clock_cancellation φ hφ hφi K hK H hH hr hψ Ψ hΨ₀ hΨ W V hW hS u hu z
  have hw:(Ψ u z).1-z.1=r • (D u 1 (1/2)-D 0 1 (1/2))-(δ/(R^2/L)) • S:=hh.1
  have hg:(Ψ u z).2-z.2=δ • G:=by
    refine hh.2.trans ?_
    unfold G
    apply congrArg (fun y:E=>δ • y)
    exact intervalIntegral.integral_congr (fun t _=>hg0 t)
  let Zfun:=fun t b=> (r*(R^2/L)) •
    ((∫j in (0:ℝ)..b,orderedForce A f r x (Ψ t z).1 (Ψ t z).2 0 (tilt R L j))-
      ∫j in (0:ℝ)..(1/2),orderedForce A f r x (Ψ t z).1 (Ψ t z).2 0 (tilt R L j))
  have hV(b)(hb:b∈unit):(Ψ u z).2+Zfun u b=A (tilt R L b) 0 x (Ψ u z).2:=by
    have h:=vertical A f hr hA hZ he.le h₀ hq x (Ψ u z).1 (Ψ u z).2 b hb
    rw [show Zfun u b=(r*(R^2/L)) • (∫ v in (1/2:ℝ)..b,orderedForce A f r x (Ψ u z).1 (Ψ u z).2 0 (tilt R L v)) by
      dsimp only [Zfun];congr 1
      exact intervalIntegral.integral_interval_sub_left
        (((hq _ _ _).mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1)
        (((hq _ _ _).mono (Icc_subset_Icc_right (by norm_num:(1/2:ℝ)≤1))).intervalIntegrable_of_Icc (by norm_num))]
    exact h.symm
  have eW:=VisitGaussianExactContinuousRows.exact_reads A f p x Ψ δ z u v c hu hv hc D Zfun C (fun t ht k hk b hb=>hD t k b ht hk hb) hV hw (by simpa [F,G] using hg)
  simpa only [Zfun,Z,F,S,G,time_zero] using eW
end
end ColdStartV13.VisitGaussianPhysicalStencilRewrite
#print axioms ColdStartV13.VisitGaussianPhysicalStencilRewrite.actual

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
namespace ColdStartV13.VisitGaussianJointStencilChart
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "P"=>ℝ×ℝ×(E×E)

def domain (p:ℕ) (R L b:ℝ):Set P:=
  {q|time p R q.1∈Ioo (-b) b ∧ tilt R L q.2.1∈Ioo (-b) b ∧
    0<1-(time p R q.1)^2-(tilt R L q.2.1)^2}

theorem domain_open(p:ℕ)(R L b:ℝ):IsOpen (domain (ι:=ι) p R L b):=by
  let T:=fun q:P=>time p R q.1
  let Z:=fun q:P=>tilt R L q.2.1
  have hT:Continuous T:=by dsimp [T,time];fun_prop
  have hZ:Continuous Z:=by dsimp [Z,tilt];fun_prop
  have hD:Continuous (fun q:P=>1-(T q)^2-(Z q)^2):=by fun_prop
  exact (isOpen_Ioo.preimage hT).inter ((isOpen_Ioo.preimage hZ).inter (isOpen_Ioi.preimage hD))

def row (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r R L:ℝ) (x:E) (q:P):E:=
  orderedForce A f r x q.2.2.1 q.2.2.2 (time p R q.1) (tilt R L q.2.1)

theorem row_c1 (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ)):
    ContDiffOn ℝ 1 (row A f p r R L x) (domain p R L b):=by
  let S:=domain (ι:=ι) p R L b
  let T:=fun q:P=>time p R q.1
  let Z:=fun q:P=>tilt R L q.2.1
  let W:=fun q:P=>q.2.2.1
  let G:=fun q:P=>q.2.2.2
  let M:=fun q:P=>A (Z q) 0 x (G q)
  let X:=fun q:P=>x+(r*Z q) • M q
  let N:=fun q:P=>A (T q) (Z q) (X q) (W q)
  let H:=fun q:P=>1-(T q)^2-(Z q)^2
  have hT:ContDiff ℝ 1 T:=by dsimp [T,time];fun_prop
  have hZ:ContDiff ℝ 1 Z:=by dsimp [Z,tilt];fun_prop
  have hM:ContDiffOn ℝ 1 M S:=by
    let m:=fun q:P=>(Z q,(0:ℝ),x,G q)
    have h:ContDiff ℝ 1 m:=by dsimp [m,G];fun_prop
    exact hAC.comp h.contDiffOn (fun q hq=>⟨hq.2.1,mem_univ _⟩)
  have hX:ContDiffOn ℝ 1 X S:=contDiffOn_const.add ((contDiffOn_const.mul hZ.contDiffOn).smul hM)
  have hW:ContDiff ℝ 1 W:=by dsimp [W];fun_prop
  have hN:ContDiffOn ℝ 1 N S:=
    hAC.comp (hT.contDiffOn.prodMk (hZ.contDiffOn.prodMk (hX.prodMk hW.contDiffOn)))
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  have hH:ContDiff ℝ 1 H:=by dsimp [H];fun_prop
  have hSqrt:ContDiffOn ℝ 1 (fun q=>Real.sqrt (H q)) S:=
    hH.contDiffOn.sqrt (fun q hq=>(show 0<H q from hq.2.2).ne')
  have hwidth:ContDiffOn ℝ 1 (fun q=>r*Real.sqrt (H q)) S:=contDiffOn_const.mul hSqrt
  have hcenter:ContDiffOn ℝ 1 (fun q=>X q+(r*T q) • N q) S:=
    hX.add ((contDiffOn_const.mul hT.contDiffOn).smul hN)
  exact hf.comp (hwidth.prodMk hcenter) (fun q hq=>⟨mul_pos hr (Real.sqrt_pos.2 hq.2.2),mem_univ _⟩)

def tiltSlope (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r R L:ℝ) (x:E) (q:P):E:=
  fderiv ℝ (row A f p r R L x) q (0,1,0,0)

theorem tiltSlope_cont (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ)):
    ContinuousOn (tiltSlope A f p r R L x) (domain p R L b):=by
  have hh:ContinuousOn (fderiv ℝ (row A f p r R L x)) (domain p R L b):=
    (row_c1 A f p hr x hf hAC).continuousOn_fderiv_of_isOpen (domain_open p R L b) le_rfl
  exact hh.clm_apply continuousOn_const

theorem tiltSlope_deriv (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (v c:ℝ) (w g:E) (hq:(v,c,w,g)∈domain p R L b):
    HasDerivAt (fun q=>row A f p r R L x (v,q,w,g)) (tiltSlope A f p r R L x (v,c,w,g)) c:=by
  have hd:=(((row_c1 A f p hr x hf hAC) (v,c,w,g) hq).contDiffAt
    ((domain_open p R L b).mem_nhds hq)).differentiableAt one_ne_zero
  exact hd.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c v).prodMk
    ((hasDerivAt_id c).prodMk ((hasDerivAt_const c w).prodMk (hasDerivAt_const c g))))

theorem midpoint (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b e s:ℝ}
    (hr:0<r) (hs:0<s) (hb:s<b) (he:0<e)
    (h₀:∀θ x w,A 0 θ x w=w)
    (hA:∀v∈Ioo (-b) b,∀θ,|θ|≤e→∀x w,HasDerivAt (fun u=>A u θ x w)
      ((-r) • f (r*Real.sqrt (1-v^2-θ^2)) (x+(r*v) • A v θ x w)) v)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s) (hT1:time p R 1=s)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (heven:∀t∈Icc (0:ℝ) s,∀θ x w,A t (-θ) x w=A t θ x w)
    (hZ:∀z∈unit,tilt R L z∈Ioo (-b) b) (hZε:∀z∈unit,|tilt R L z|≤e)
    (x w g:E):
    (∫v in (0:ℝ)..1,gradeWeight p R v • tiltSlope A f p r R L x (v,1/2,w,g))
      =(R^2/L) • fderiv ℝ (fun y=>A s 0 y w) x g:=by
  let F:=fun c v=>gradeWeight p R v • row A f p r R L x (v,c,w,g)
  let D:=fun c v=>gradeWeight p R v • tiltSlope A f p r R L x (v,c,w,g)
  let m:=fun q:ℝ×ℝ=>(q.2,q.1,w,g)
  have hm:Continuous m:=continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
  have hbox:Icc ((1/2:ℝ)-1/4) (1/2+1/4)⊆unit:=by
    intro a ha;exact ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hd(v c:ℝ)(hv:v∈unit)(hc:c∈unit):(v,c,w,g)∈domain p R L b:=by
    have ht:time p R v∈Ioo (-b) b:=⟨by linarith only [hs,hb,(hT v hv).1],(hT v hv).2.trans_lt hb⟩
    exact ⟨ht,hZ c hc,hpos _ ht _ (hZε c hc)⟩
  have hmaps:MapsTo m (Icc ((1/2:ℝ)-1/4) (1/2+1/4) ×ˢ unit) (domain p R L b):=
    fun q hq=>hd _ _ hq.2 (hbox hq.1)
  have hc:Continuous (fun q:ℝ×ℝ=>gradeWeight p R q.2):=(grade_cont p R).comp continuous_snd
  have hFc:ContinuousOn (fun q:ℝ×ℝ=>F q.1 q.2) (Icc ((1/2:ℝ)-1/4) (1/2+1/4) ×ˢ unit):=
    hc.continuousOn.smul ((row_c1 A f p hr x hf hAC).continuousOn.comp hm.continuousOn hmaps)
  have hDc:ContinuousOn (fun q:ℝ×ℝ=>D q.1 q.2) (Icc ((1/2:ℝ)-1/4) (1/2+1/4) ×ˢ unit):=
    hc.continuousOn.smul ((tiltSlope_cont A f p hr x hf hAC).comp hm.continuousOn hmaps)
  have hi:=VisitGaussianCompactSlopeIntegral.actual F D (1/2) (1/4) (by norm_num) hFc hDc
    (fun c hc v hv=>by
      have h:HasDerivAt (fun q=>gradeWeight p R v • row A f p r R L x (v,q,w,g))
        (gradeWeight p R v • tiltSlope A f p r R L x (v,c,w,g)) c:=
        (tiltSlope_deriv A f p hr x hf hAC v c w g (hd v c hv (hbox (Ioo_subset_Icc_self hc)))).const_smul (gradeWeight p R v)
      exact h)
  have ha:=VisitGaussianGradedPrimitive.signed_at_zero A f p (L:=L) hr hs hb he h₀ hA hT hf.continuousOn hpos hAC heven x w g 1 (by norm_num [unit])
  rw [hT1] at ha
  exact hi.unique ha

end
end ColdStartV13.VisitGaussianJointStencilChart
#print axioms ColdStartV13.VisitGaussianJointStencilChart.row_c1
#print axioms ColdStartV13.VisitGaussianJointStencilChart.tiltSlope_deriv
#print axioms ColdStartV13.VisitGaussianJointStencilChart.midpoint
 
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open ColdStartV13.VisitGaussianJointStencilChart
namespace ColdStartV13.VisitGaussianPhysicalStencilPrice
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "P"=>ℝ×ℝ×(E×E)

theorem center_column_cont (A:ℝ→ℝ→E→E→E) {s b:ℝ} (hs:0<s) (hb:s<b)
    (hAC:ContDiffOn ℝ 1 (fun q:AngleState E=>A q.1 q.2.1 q.2.2.1 q.2.2.2) (Ioo (-b) b ×ˢ univ))
    (x:E):
    Continuous (fun z:E×E=>fderiv ℝ (fun y=>A s 0 y z.1) x z.2):=by
  let B:=fun q:E×E=>A s 0 q.1 q.2
  let m:=fun q:E×E=>(s,(0:ℝ),q.1,q.2)
  have hm:ContDiff ℝ 1 m:=by dsimp [m];fun_prop
  have hm':MapsTo m univ (Ioo (-b) b ×ˢ (univ:Set (ℝ×(E×E)))):=
    fun q _=>⟨⟨by linarith only [hs,hb],hb⟩,mem_univ _⟩
  have hB:ContDiff ℝ 1 B:=contDiffOn_univ.1 (hAC.comp hm.contDiffOn hm')
  have e(q:E×E):fderiv ℝ (fun y=>A s 0 y q.1) x q.2=fderiv ℝ B (x,q.1) (q.2,0):=by
    have h':HasFDerivAt B (fderiv ℝ B (x,q.1)) (x,q.1):=(hB.differentiable one_ne_zero _).hasFDerivAt
    have hi:HasFDerivAt (fun y:E=>(y,q.1)) (ContinuousLinearMap.inl ℝ E E) x:=hasFDerivAt_prodMk_left x q.1
    have H:=congrArg (fun T:E→L[ℝ] E=>T q.2) (h'.comp x hi).fderiv
    have hBcomp:B ∘ (fun y:E=>(y,q.1))=(fun y:E=>A s 0 y q.1):=rfl
    rw [hBcomp] at H
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using H
  simp only [e]
  exact ((hB.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_fst)).clm_apply
    (continuous_snd.prodMk continuous_const)

end
end ColdStartV13.VisitGaussianPhysicalStencilPrice
#print axioms ColdStartV13.VisitGaussianPhysicalStencilPrice.center_column_cont

