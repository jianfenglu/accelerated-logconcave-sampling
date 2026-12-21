import ColdStartV13.VisitGaussianPhysicalStencilCore

open Set Filter MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open ColdStartV13.Quadrature ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianDCTErrorRegularity
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace Ω] [NormedSpace ℝ E] in
theorem value_time {Δ:ℝ→ℝ→ℝ→Ω→E}
    (h:∀z:Ω,ContinuousOn (fun q:ℝ×ℝ×ℝ=>Δ q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit))
    (z:Ω) (v c:ℝ) (hv:v∈unit) (hc:c∈unit):
    ContinuousOn (fun t=>Δ t v c z) unit:=by
  let i:=fun t:ℝ=>(t,v,c)
  have hi:Continuous i:=continuous_id.prodMk continuous_const
  exact (h z).comp hi.continuousOn (fun t ht=>⟨ht,hv,hc⟩)

omit [MeasurableSpace Ω] [NormedSpace ℝ E] in
theorem value_horizontal {Δ:ℝ→ℝ→ℝ→Ω→E}
    (h:∀z:Ω,ContinuousOn (fun q:ℝ×ℝ×ℝ=>Δ q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit))
    (z:Ω) (t c:ℝ) (ht:t∈unit) (hc:c∈unit):
    ContinuousOn (fun v=>Δ t v c z) unit:=by
  let i:=fun v:ℝ=>(t,v,c)
  have hi:Continuous i:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact (h z).comp hi.continuousOn (fun v hv=>⟨ht,hv,hc⟩)

omit [MeasurableSpace Ω] [NormedSpace ℝ E] in
theorem value_tilt {Δ:ℝ→ℝ→ℝ→Ω→E}
    (h:∀z:Ω,ContinuousOn (fun q:ℝ×ℝ×ℝ=>Δ q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit))
    (z:Ω) (t v:ℝ) (ht:t∈unit) (hv:v∈unit):
    ContinuousOn (fun c=>Δ t v c z) unit:=by
  let i:=fun c:ℝ=>(t,v,c)
  have hi:Continuous i:=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact (h z).comp hi.continuousOn (fun c hc=>⟨ht,hv,hc⟩)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem gridM (n:ℕ) (w:ℕ→ℝ) (F:ℝ→Ω→E)
    (hF:∀t∈unit,Measurable (F t)):
    Measurable (fun z=>gridRead n w (fun t=>F t z)):=by
  simp only [gridRead_eq]
  exact Finset.measurable_fun_sum _ (fun j _=>(hF (node n j) (node_mem_unitInterval n j)).const_smul (datumWeight n w j))

theorem cubeM (p q m:ℕ) (w a b:ℕ→ℝ) (F:ℝ→ℝ→ℝ→Ω→E)
    (hF:∀t∈unit,∀v∈unit,∀c∈unit,Measurable (F t v c)):
    Measurable (fun z=>gridRead m w (fun c=>gridRead p a (fun t=>gridRead q b (fun v=>F t v c z)))):=by
  refine gridM m w (fun c z=>gridRead p a (fun t=>gridRead q b (fun v=>F t v c z))) ?_
  intro c hc
  refine gridM p a (fun t z=>gridRead q b (fun v=>F t v c z)) ?_
  intro t ht
  exact gridM q b (fun v z=>F t v c z) (fun v hv=>hF t ht v hv c hc)

theorem cubeValueM (p q m:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (u v c:ℝ)
    (hF:∀t∈unit,∀v∈unit,∀c∈unit,Measurable (F t v c)):
    Measurable (fun z=>interpolateCube p q m (fun t x y=>F t x y z) u v c):=
  cubeM p q m (fun j=>mode j c) (fun j=>mode j u) (fun j=>mode j v) F hF

theorem cubeSlopeM (p q m:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (u v:ℝ)
    (hF:∀t∈unit,∀v∈unit,∀c∈unit,Measurable (F t v c)):
    Measurable (fun z=>interpolateCubeSlopeZ p q m (fun t x y=>F t x y z) u v (1/2)):=
  cubeM p q m (fun j=>modeSlope j (1/2)) (fun j=>mode j u) (fun j=>mode j v) F hF

end
end ColdStartV13.VisitGaussianDCTErrorRegularity
#print axioms ColdStartV13.VisitGaussianDCTErrorRegularity.cubeSlopeM

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open ColdStartV13.VisitGaussianJointStencilChart
namespace ColdStartV13.VisitGaussianPhysicalStencilRegularity
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "P"=>ℝ×ℝ×(E×E)

set_option maxHeartbeats 500000 in
theorem raw (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b e s:ℝ}
    (hr:0<r) (hs:0<s) (hb:s<b)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (hZ:∀z∈unit,tilt R L z∈Ioo (-b) b) (hZε:∀z∈unit,|tilt R L z|≤e)
    (Ψ:ℝ→(E×E)→E×E) (x:E)
    (hmΨ:∀t∈unit,Measurable (Ψ t)) (hΨc:∀z,ContinuousOn (fun t=>Ψ t z) unit):
    let F:=fun u v c z=>row A f p r R L x (v,c,(Ψ u z).1,(Ψ u z).2)
    let Dθ:=fun u v z=>tiltSlope A f p r R L x (v,1/2,(Ψ u z).1,(Ψ u z).2)
    (∀u∈unit,∀v∈unit,∀c∈unit,Measurable (F u v c)) ∧
    (∀u∈unit,∀v∈unit,Measurable (Dθ u v)) ∧
    (∀z:E×E,ContinuousOn (fun q:ℝ×ℝ×ℝ=>F q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit)) ∧
    ∀z:E×E,ContinuousOn (fun q:ℝ×ℝ=>Dθ q.1 q.2 z) (unit ×ˢ unit):=by
  intro F Dθ
  let F₀:=row A f p r R L x
  let J₀:=tiltSlope A f p r R L x
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hT'(v:ℝ)(hv:v∈unit):time p R v∈Ioo (-b) b:=
    ⟨by linarith only [hs,hb,(hT v hv).1],(hT v hv).2.trans_lt hb⟩
  have hp(v c:ℝ)(hv:v∈unit)(hc:c∈unit)(z:E×E):(v,c,z.1,z.2)∈domain p R L b:=
    ⟨hT' v hv,hZ c hc,hpos _ (hT' v hv) _ (hZε c hc)⟩
  have hRF:ContinuousOn F₀ (domain p R L b):=(row_c1 A f p hr x hf hAC).continuousOn
  have hRD:ContinuousOn J₀ (domain p R L b):=tiltSlope_cont A f p hr x hf hAC
  have hC(H:P→E)(hH:ContinuousOn H (domain p R L b)) (v c:ℝ)(hv:v∈unit)(hc:c∈unit):
      Continuous (fun q:E×E=>H (v,c,q.1,q.2)):=by
    let f:=fun q:E×E=>(v,c,q.1,q.2)
    have hf:Continuous f:=continuous_const.prodMk (continuous_const.prodMk continuous_id)
    exact continuousOn_univ.1 (hH.comp hf.continuousOn (fun q _=>hp v c hv hc q))
  have hmf(t)(ht:t∈unit)(v)(hv:v∈unit)(c)(hc:c∈unit):Measurable (F t v c):=
    (hC F₀ hRF v c hv hc).measurable.comp (hmΨ t ht)
  have hmj(t)(ht:t∈unit)(v)(hv:v∈unit):Measurable (Dθ t v):=
    (hC J₀ hRD v (1/2) hv hmid).measurable.comp (hmΨ t ht)
  have hFC(z:E×E):ContinuousOn (fun q:ℝ×ℝ×ℝ=>F q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit):=by
    let f:=fun q:ℝ×ℝ×ℝ=>(q.2.1,q.2.2,Ψ q.1 z)
    have h:ContinuousOn f (unit ×ˢ unit ×ˢ unit):=
      continuous_snd.fst.continuousOn.prodMk (continuous_snd.snd.continuousOn.prodMk
        ((hΨc z).comp continuous_fst.continuousOn (fun q hq=>hq.1)))
    exact hRF.comp h (fun q hq=>hp q.2.1 q.2.2 hq.2.1 hq.2.2 (Ψ q.1 z))
  have hJC(z:E×E):ContinuousOn (fun q:ℝ×ℝ=>Dθ q.1 q.2 z) (unit ×ˢ unit):=by
    let f:=fun q:ℝ×ℝ=>(q.2,(1/2:ℝ),Ψ q.1 z)
    have h:ContinuousOn f (unit ×ˢ unit):=
      continuous_snd.continuousOn.prodMk (continuousOn_const.prodMk
        ((hΨc z).comp continuous_fst.continuousOn (fun q hq=>hq.1)))
    exact hRD.comp h (fun q hq=>hp q.2 (1/2) hq.2 hmid (Ψ q.1 z))
  exact ⟨hmf,hmj,hFC,hJC⟩

theorem actual (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p m:ℕ) {r R L b e s:ℝ}
    (hr:0<r) (hs:0<s) (hb:s<b)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (hZ:∀z∈unit,tilt R L z∈Ioo (-b) b) (hZε:∀z∈unit,|tilt R L z|≤e)
    (Ψ:ℝ→(E×E)→E×E) (x:E)
    (hmΨ:∀t∈unit,Measurable (Ψ t)) (hΨc:∀z,ContinuousOn (fun t=>Ψ t z) unit):
    let F:=fun u v c z=>row A f p r R L x (v,c,(Ψ u z).1,(Ψ u z).2)
    let Dθ:=fun u v z=>tiltSlope A f p r R L x (v,1/2,(Ψ u z).1,(Ψ u z).2)
    let Δ:=fun u v c z=>interpolateCube (m^2) m m (fun t y j=>F t y j z) u v c-F u v c z
    let Δθ:=fun u v z=>interpolateCubeSlopeZ (m^2) m m (fun t y j=>F t y j z) u v (1/2)-Dθ u v z
    (∀u∈unit,∀v∈unit,∀z∈unit,Measurable (Δ u v z)) ∧
    (∀u∈unit,∀v∈unit,Measurable (Δθ u v)) ∧
    (∀noise,∀u∈unit,∀z∈unit,ContinuousOn (fun v=>Δ u v z noise) unit) ∧
    (∀noise,∀v∈unit,∀z∈unit,ContinuousOn (fun u=>Δ u v z noise) unit) ∧
    (∀noise,∀u∈unit,∀v∈unit,ContinuousOn (fun z=>Δ u v z noise) unit) ∧
    (∀noise,ContinuousOn (fun p:ℝ×ℝ=>Δθ p.1 p.2 noise) (unit ×ˢ unit)):=by
  intro F Dθ Δ Δθ
  obtain ⟨hmf,hmj,hFC,hJC⟩:=raw A f p hr hs hb hT hf hpos hAC hZ hZε Ψ x hmΨ hΨc
  have hΔ(z:E×E):ContinuousOn (fun q:ℝ×ℝ×ℝ=>Δ q.1 q.2.1 q.2.2 z) (unit ×ˢ unit ×ˢ unit):=
    (VisitGaussianDCTContinuity.value (m^2) m m (fun t y j=>F t y j z)).continuousOn.sub (hFC z)
  have hΔθ(z:E×E):ContinuousOn (fun q:ℝ×ℝ=>Δθ q.1 q.2 z) (unit ×ˢ unit):=
    (VisitGaussianDCTContinuity.midpoint (m^2) m m (fun t y j=>F t y j z)).continuousOn.sub (hJC z)
  refine ⟨?_,?_,?_,?_,?_,hΔθ⟩
  · intro u hu v hv c hc
    exact (VisitGaussianDCTErrorRegularity.cubeValueM (m^2) m m F u v c hmf).sub (hmf u hu v hv c hc)
  · intro u hu v hv
    exact (VisitGaussianDCTErrorRegularity.cubeSlopeM (m^2) m m F u v hmf).sub (hmj u hu v hv)
  · intro z u hu c hc
    exact VisitGaussianDCTErrorRegularity.value_horizontal hΔ z u c hu hc
  · intro z v hv c hc
    exact VisitGaussianDCTErrorRegularity.value_time hΔ z v c hv hc
  · intro z u hu v hv
    exact VisitGaussianDCTErrorRegularity.value_tilt hΔ z u v hu hv
end
end ColdStartV13.VisitGaussianPhysicalStencilRegularity
#print axioms ColdStartV13.VisitGaussianPhysicalStencilRegularity.actual

