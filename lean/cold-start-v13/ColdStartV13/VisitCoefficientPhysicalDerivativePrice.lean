
import ColdStartV13.VisitCoefficientPhysicalRawRead
namespace ColdStartV13.VisitCoefficientPhysicalDerivativePrice
open Set Filter Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.QuadratureError
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.GainAngleRead
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.GainAngleFlow
open ColdStartV13.VisitCoefficientDerivativeStencils ColdStartV13.VisitCoefficientAllClockRows
open ColdStartV13.VisitRMS
open scoped ContDiff Topology
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E
local notation "P"=>ℝ×ℝ×Z

theorem continuous_render {W:Type*} [TopologicalSpace W] {p:ℕ} {R L b:ℝ} (T:P→W)
    (h:ContinuousOn T (domain p R L b)) (v c:ℝ)
    (hc:∀z:Z,(v,c,z)∈domain p R L b):Continuous (fun z:Z=>T (v,c,z)) :=
  continuousOn_univ.1 (h.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
       (fun z _=>hc z))

theorem actual (μ:Measure Z) [SFinite μ]
    (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (x:E) (p:ℕ) (hp:1≤p)
    {r q L b u BV BS BU:ℝ} (hr:0<r) (hL:0≤L) (hψ:0<(q^2)^2/L) (hBS:0≤BS) (hBU:0≤BU)
    (hα:((2^p:ℕ):ℝ)*alpha p (q^2)≤L) (hu:u∈unit)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun pt:AngleState E=>A pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) (Ioo (-b) b ×ˢ univ))
    (dom:∀v∈unit,∀c∈unit,∀y:Z,(v,c,y)∈domain p (q^2) L b)
    (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (K:E→E→E) (hK:Continuous (fun z:Z=>K z.1 z.2)) (H:E→E) (hH:Continuous H)
    (Ψ:ℝ→Z→Z) (hmΨ:∀t∈unit,Measurable (Ψ t))
    (hΨ:∀t∈unit,∀z,HasDerivAt (fun s=>Ψ s z)
       (let y:=Ψ t z;(1/2:ℝ) • (-(fderiv ℝ φ.symm (φ y.1) (K y.1 y.2)),H y.1)) t)
    (hP:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p (q^2) v • row A f p r (q^2) L x (v,1/2,y))=r⁻¹ • (y.1-φ y.1))
    (hS:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p (q^2) v • tiltSlope A f p r (q^2) L x (v,1/2,y))=
      ((q^2)^2/L) • K y.1 y.2)
    (hF:∀y:Z,row A f p r (q^2) L x (0,1/2,y)-row A f p r (q^2) L x (1,1/2,y)=H y.1):
    let F:=fun t v c z=>row A f p r (q^2) L x (v,c,Ψ t z)
    let DZ:=fun v z=>tiltSlope A f p r (q^2) L x (v,1/2,Ψ u z)
    let DU:=fun v z=>derivWithin (fun t=>F t v (1/2) z) unit u
    let m:ℕ:=2^p
    let Q:=fun v c z=>interpolateCube (m^2) m m (fun t k j=>F t k j z) u v c
    let QS:=fun v z=>interpolateCubeSlopeZ (m^2) m m (fun t k j=>F t k j z) u v (1/2)
    let QU:=fun v z=>U p (fun t k j=>F t k j z) u v
    (∀v∈unit,MemLp (Q v (1/2)-F u v (1/2)) 2 μ ∧ rms μ (Q v (1/2)-F u v (1/2))≤BV)→
    (∀v∈unit,MemLp (QS v-DZ v) 2 μ ∧ rms μ (QS v-DZ v)≤BS)→
    (∀v∈unit,MemLp (QU v-DU v) 2 μ ∧ rms μ (QU v-DU v)≤BU)→
    ∀b₀ term,
      let g:=fun (y:Z)=>(1/2:ℝ) • (-(fderiv ℝ φ.symm (φ y.1) (K y.1 y.2)),H y.1)
      let D:=fun z=>(∑j:Cube p,coeff p q L r u true b₀ term j • F (node (m^2) j.1) (node m j.2.1) (node m j.2.2) z)-
       fderiv ℝ (VisitFreshSignedEndpoint.read φ b₀ term) (Ψ u z) (g (Ψ u z))
      MemLp D 2 μ ∧ rms μ D≤(if b₀ then BV else (if term then 0 else r*L*BU)+((1/2:ℝ)/((q^2)^2/L))*L*BS):=by
  intro F DZ DU m Q QS QU HBV HBS HBU b₀ term g D
  let R:=q^2
  let F₀:=row A f p r R L x
  let J₀:=tiltSlope A f p r R L x
  let J:=fun v z=>fderiv ℝ F₀ (v,1/2,Ψ u z) (0,0,g (Ψ u z))
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]

  have DU_eq (v:ℝ) (hv:v∈unit)(z:Z):DU v z=J v z:=
    VisitCoefficientPhysicalRawRead.clock_eval A f p hr x hf hA Ψ u v hu z _ (hΨ u hu z) (dom v hv _ hmid (Ψ u z))

  have hg:Continuous g:=by
    have hs:Continuous (fderiv ℝ φ.symm):=hφi.continuous_fderiv (by norm_num)
    let v0:=fun y:Z=>(-(fderiv ℝ φ.symm (φ y.1) (K y.1 y.2)),H y.1)
    have h0:Continuous v0:=by
      simpa only [v0,Function.comp_def,Pi.neg_apply] using
        (((hs.comp (hφ.continuous.comp continuous_fst)).clm_apply hK).neg.prodMk (hH.comp continuous_fst))
    rw [show g=(1/2:ℝ) • v0 from rfl]
    exact h0.const_smul _
  have hRF:ContinuousOn F₀ (domain p R L b):=(row_c1 A f p (R:=R) (L:=L) hr x hf hA).continuousOn
  have hRD:ContinuousOn J₀ (domain p R L b):=tiltSlope_cont A f p (R:=R) (L:=L) hr x hf hA
  have hRJ:ContinuousOn (fderiv ℝ F₀) (domain p R L b):=
    (row_c1 A f p (R:=R) (L:=L) hr x hf hA).continuousOn_fderiv_of_isOpen (domain_open p R L b) le_rfl
  have fm(t)(ht:t∈unit)(v)(hv:v∈unit)(c)(hc:c∈unit):Measurable (F t v c):=
    (continuous_render F₀ hRF v c (dom v hv c hc)).measurable.comp (hmΨ t ht)
  have zm(v)(hv:v∈unit):Measurable (DZ v):=
    (continuous_render J₀ hRD v (1/2) (dom v hv _ hmid)).measurable.comp (hmΨ u hu)
  have jm(v)(hv:v∈unit):Measurable (J v):=by
    have h:Continuous (fun z:Z=>fderiv ℝ F₀ (v,1/2,z) (0,0,g z)):=
      (continuous_render _ hRJ v (1/2) (dom v hv _ hmid)).clm_apply (continuous_const.prodMk (continuous_const.prodMk hg))
    exact h.measurable.comp (hmΨ u hu)
  have um(v)(hv:v∈unit):Measurable (DU v):=by
    rw [show DU v=J v from funext (DU_eq v hv)];exact jm v hv
  have zc(z:Z):ContinuousOn (fun v=>DZ v z) unit:=
    hRD.comp (continuous_id.prodMk continuous_const).continuousOn (fun v hv=>dom v hv _ hmid _)
  have jc(z:Z):ContinuousOn (fun v=>J v z) unit:=
    (hRJ.comp (continuous_id.prodMk continuous_const).continuousOn (fun v hv=>dom v hv _ hmid _)).clm_apply continuousOn_const
  have uc(z:Z):ContinuousOn (fun v=>DU v z) unit:=(jc z).congr (fun v hv=>DU_eq v hv z)
  have gM (n:ℕ) (w:ℕ→ℝ) (T:ℝ→Z→E)(H:∀k:ℕ,Measurable (T (node n k))):
      Measurable (fun z=>gridRead n w (fun t=>T t z)):=by
    simp only [gridRead_eq]
    exact Finset.measurable_fun_sum _ (fun j _=>(H j).const_smul (datumWeight n w j))
  have qsm(v:ℝ):Measurable (QS v):=by
    dsimp only [QS,interpolateCubeSlopeZ,interpolateUV,interpolateSlope,interpolate]
    apply gM
    intro k;apply gM
    intro i;apply gM
    intro j;exact fm _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval _ _)
  have qum(v:ℝ):Measurable (QU v):=by
    dsimp only [QU,U,interpolateSlope,interpolate]
    apply gM
    intro k;apply gM
    intro j;exact fm _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval _ _) _ hmid

  let obs:=fun z=>fderiv ℝ (VisitFreshSignedEndpoint.read φ b₀ term) (Ψ u z) (g (Ψ u z))

  have eqObs(z:Z):VisitCoefficientExactRatePrice.reference p q L r u F DU DZ b₀ term z=obs z:=
    VisitCoefficientPhysicalRawRead.actual A f p hr x hf hA (fun v hv y=>dom v hv _ hmid y) φ hφ hφi
      K H Ψ hΨ hP hS hF hψ u hu b₀ term z
  have eq: D=VisitCoefficientRawRatePieces.native p q L r u F b₀ term-
      VisitCoefficientExactRatePrice.reference p q L r u F DU DZ b₀ term:=by
    funext z
    exact congrArg (fun a:E=>(∑j:Cube p,coeff p q L r u true b₀ term j • F (node (m^2) j.1) (node m j.2.1) (node m j.2.2) z)-a) (eqObs z).symm
  rw [eq]
  exact VisitCoefficientExactRatePrice.price μ p hp q L r u BV BS BU F DU DZ b₀ term hL hr.le
    (div_nonneg (by norm_num) hψ.le) hBS hBU hα HBV HBS HBU
    (fun v hv=>(qsm v).sub (zm v hv)) (fun v hv=>(qum v).sub (um v hv)) zc uc

end
end ColdStartV13.VisitCoefficientPhysicalDerivativePrice
#print axioms ColdStartV13.VisitCoefficientPhysicalDerivativePrice.actual

