import ColdStartV13.VisitGaussianTrueClockRMS
import ColdStartV13.VisitGaussianSliceEnvelope
import ColdStartV13.VisitClockCancellation
import ColdStartV13.VisitGaussianZeroMismatch
open Set Filter Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianSliceEnvelope
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianOperator
open scoped ContDiff Topology
namespace ColdStartV13.VisitGaussianClockInterpolate
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {Ω:Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
local notation "E"=>V ι

theorem restricted_meas {μ:Measure Ω} [SFinite μ] {H:ℝ×Ω→ℝ}
    (h:ContinuousOn H (unit ×ˢ univ)):AEStronglyMeasurable H (unitLaw.prod μ):=by
  let a:=fun t:ℝ=>max 0 (min t 1)
  have hat(t):a t∈unit:=⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc:Continuous (fun p:ℝ×Ω=>(a p.1,p.2)):=by dsimp [a];fun_prop
  have hcon:Continuous (fun p:ℝ×Ω=>H (a p.1,p.2)):=h.comp_continuous hc (fun p=>⟨hat p.1,trivial⟩)
  apply hcon.aestronglyMeasurable.congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=unitLaw) (ν:=μ)).ae ae_unit] with p hp
  simp only [a,min_eq_left hp.2,max_eq_right hp.1]

def Kprice (Λ C M:ℝ) (n:ℕ):ℝ:=(16*Λ^4*C^2)^n*(16*Λ^2*C^2*M)

def bank (ρ c:ℝ) (K:Matrix ι) (f:E→ℝ):ℕ→E→ℝ
 | 0=>fun z=>c-f z
 | n+1=>fun z=> -(powers ρ K (grad ρ f) n z)

theorem packet (μ:Measure Ω) [SFinite μ] (ρ Λ C M c:ℝ) (hρ:ρ^2≤1) (hΛ:1≤Λ) (hM:0≤M)
    (K:Matrix ι) (hK:∀ i j,Good (K i j)) (hsk:∀ i j z,K i j z= -K j i z)
    (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (hG:∀ i,Good (grad ρ f i)) (N:ℕ) (hN:(N:ℝ)≤Λ)
    (hOp:∀ s≤N,Operator ρ Λ s 0 C K) (hI:Budget ρ Λ N M (grad ρ f))
    (P:ℝ→Ω→E) (hc:ContinuousOn (fun p:ℝ×Ω=>P p.1 p.2) (unit ×ˢ univ))
    (hp:∀u∈unit,MeasurePreserving (P u) μ (gaussian ι))
    (hP:∀u∈unit,∀z,HasDerivAt (fun t=>P t z) (vel ρ K (P u z)) u)
    (k p m:ℕ) (hpar:2*(k+4)+1≤N) (hp0:0<p) (hm:m≤p+1) (hfreq:2*(k+4)≤m)
    (u:ℝ) (hu:u∈unit):
    let F:=fun t z=>c-f (P t z)
    let D:=fun z=>F u z-QuadratureTensor.interpolate p (fun t=>F t z) u
    let DCT:=(1+valueNorm p)*(2/((m-1:ℕ):ℝ)^(k+1))
    MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤DCT^2*(2*Kprice Λ C M (k+3)+Kprice Λ C M (k+4)):=by
  intro F D DCT
  let J:=fun n t z=>bank ρ c K f n (P t z)
  have hs(n):ContDiff ℝ ∞ (bank ρ c K f n):=by
    cases n with
    | zero=>exact contDiff_const.sub hf
    | succ n=>exact (powers_good ρ K hK _ hG n).smooth.neg
  have Hc(n):ContinuousOn (fun y:ℝ×Ω=>J n y.1 y.2) (unit ×ˢ univ):=(hs n).continuous.comp_continuousOn hc
  have ht(n)(z):ContinuousOn (fun t=>J n t z) unit:=
    (Hc n).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h=>⟨h,trivial⟩)
  have hd(n)(v)(hv:v∈unit)(z):HasDerivAt (fun t=>J n t z) (J (n+1) v z) v:=by
    cases n with
    | zero=>
      have h:=(((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v (hP v hv z)).const_sub c)
      have he:=flux_directional ρ K hK hsk f hf (P v z)
      simpa only [J,bank,powers,he,Function.comp_apply] using h
    | succ n=>
      let g:=powers ρ K (grad ρ f) n
      have hgs:ContDiff ℝ ∞ g:=(powers_good ρ K hK _ hG n).smooth
      have h:=((hgs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v (hP v hv z)).neg
      change HasDerivAt (fun t=> -g (P t z)) (-flux ρ K (grad ρ g) (P v z)) v
      rw [flux_directional ρ K hK hsk g hgs];exact h
  have hprice(n)(hn:2*n+1≤N)(v)(hv:v∈unit):
      MemLp (J (n+1) v) 2 μ ∧ (∫z,(J (n+1) v z)^2 ∂μ)≤Kprice Λ C M n:=by
    let g:=powers ρ K (grad ρ f) n
    have hg:Good g:=powers_good ρ K hK _ hG n
    have h:=iterated hρ hΛ hM K hK _ hG N hN hOp hI n 0 (by omega) 0 (by omega)
    have H:price g≤Kprice Λ C M n:=by simpa only [scalarEnergy,Fintype.sum_unique,List.ofFn_zero,scaledDerivatives,Nat.mul_zero,pow_zero,one_mul,Kprice] using h
    have hm:MemLp (fun z=>g (P v z)) 2 μ:=hg.memSq.comp_measurePreserving (hp v hv)
    refine ⟨hm.neg,?_⟩
    change (∫ z,(-g (P v z))^2 ∂μ)≤_
    simp only [even_two.neg_pow]
    have hmap:(μ.map (P v))=gaussian ι:=(hp v hv).map_eq
    have hme:AEStronglyMeasurable (fun x=>(g x)^2) (μ.map (P v)):=by rw [hmap];exact (hg.smooth.continuous.pow 2).aestronglyMeasurable
    have eq:=integral_map (hp v hv).measurable.aemeasurable hme
    rw [hmap] at eq
    exact eq.symm.le.trans H
  have hj:AEStronglyMeasurable (fun y:ℝ×Ω=>(J (k+4) y.1 y.2)^2+(J (k+4+1) y.1 y.2)^2) (unitLaw.prod μ):=
    restricted_meas (((Hc (k+4)).pow 2).add ((Hc (k+4+1)).pow 2))
  have hzu(t)(ht:t∈unit):Continuous (fun z=>F t z):= (Hc 0).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨ht,trivial⟩)
  have hD:Continuous D:=by
    apply (hzu u hu).sub
    change Continuous fun z=>QuadratureTensor.gridRead p _ (fun t=>F t z)
    simp only [VisitCoefficients.gridRead_eq]
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (hzu (node p i) (QuadratureError.node_mem_unitInterval p i))
  exact VisitGaussianSliceEnvelope.interpolate μ J k p m hp0 hm hfreq ht hd hj _ _ (hprice (k+3) (by omega)) (hprice (k+4) hpar) hu hD.aestronglyMeasurable
end
end ColdStartV13.VisitGaussianClockInterpolate
#print axioms ColdStartV13.VisitGaussianClockInterpolate.packet

open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.VisitGaussianSignedRows ColdStartV13.VisitGaussianForceMatrix
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianInverseSlots
open private ColdStartV13.VisitGaussianPhysicalInverse.entries_smooth from ColdStartV13.VisitGaussianPhysicalInverse
open ColdStartV13.VisitGaussianPhysicalB ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianFixedBudget
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianPhysicalAxisJets
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianNoiseCut ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOutputPrice ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.ClockFittedAllSlots ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockIdent ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.SignedAngularProductDiv
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshSkewOrbit ColdStartV13.VisitGaussianClockRMS
namespace ColdStartV13.VisitGaussianPureRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)







theorem actual {U:E→ℝ} {κ a r s t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (x:E) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (xgain:E) (out:Option Bool) (p:ℝ) (b:Option Bool×ι) (c:ℝ) (L k order freq:ℕ) (hord:0<order) (hfreq:freq≤order+1) (hcut:2*(k+4)≤freq) (Λ:ℝ)
    (hΛ:1≤Λ) (hΛ₀:(N:ℝ)≤Λ) (hn:2*(k+4)+1≤N) (hN:N≤2*L)
    (hΛK:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ)
    (hΛB:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ)
    (hradii:Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2)):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let ρ:=Real.sqrt (1-s^2)/2
    ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ p,S p 0=p.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S p)
        (-r • axisForce μ F r p.1 v (S p v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun p:E×E=>δ • (M p.1 p.2,meanForce μ F r x-axisForce μ F r x s (φ p.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι) ∧ (∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let G:=fun v z=>c-read Q out p xgain b (join (Ψ v z))
        let D:=fun z=>G u z-QuadratureTensor.interpolate order (fun v=>G v z) u
        let A:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
        let dct:=(1+QuadratureTensor.valueNorm order)*(2/((freq-1:ℕ):ℝ)^(k+1))
        MemLp D 2 (γ₂ ι) ∧ (∫z,(D z)^2 ∂γ₂ ι)≤dct^2*
        (2*VisitGaussianClockInterpolate.Kprice Λ 192 A (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 A (k+4)):=by
  intro F μ ρ
  obtain ⟨S,φ,hφ,hS,hφc,hV,hstat,Ψ,h₀,hΨc,hΨ⟩:=physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
  let bfield:=fun w:E=>meanForce μ F r x-axisForce μ F r x s (φ w)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
  let V:=fun z:E×E=>δ • (M z.1 z.2,bfield z.1)
  let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
  have hp(u)(hu:u∈Icc (0:ℝ) 1):MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι):=⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩
  have hdψ(u)(hu:u∈Icc (0:ℝ) 1)(z):HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u:=((hΨ u hu).2.2 z).1
  have hh:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have HK:=selected_velocity S x s δ φ bfield hρ hV hstat
  let P:=fun u z=>join (Ψ u z)
  have hPc:ContinuousOn (fun y:ℝ×(E×E)=>P y.1 y.2) ((Icc (0:ℝ) 1) ×ˢ univ):=join.continuous.comp_continuousOn hΨc
  have hPpres(u)(hu:u∈Icc (0:ℝ) 1):MeasurePreserving (P u) (γ₂ ι) (gaussian (Bool×ι)):=join_pres.comp (hp u hu)
  have hPd(u)(hu:u∈Icc (0:ℝ) 1)(z):HasDerivAt (fun t=>P t z) (vel ρ K (P u z)) u:=by
    have hl:HasDerivAt (fun t=>P t z) (join (V (Ψ u z))) u:=join.hasFDerivAt.comp_hasDerivAt u (hdψ u hu z)
    rw [HK.2];change HasDerivAt _ (join (V (cut (join (Ψ u z))))) _
    rw [cut_join];exact hl
  have hll:0<Λ:=by linarith
  have hrhosq:ρ^2≤1:=by have he:=Real.sq_sqrt hh.le;dsimp [ρ];nlinarith only [he,sq_nonneg s]
  have hK:=noise_K hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade Λ hll hΛK
  have hB:=read_data hk ha hr hr1 hsm hU hsc hLip x₀ hmode hd Y Q hY hQ out p xgain L N Λ ρ hll hρ hradii hN hΛB b
  refine ⟨S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨hp u hu,hdψ u hu,?_⟩⟩
  let _:IsProbabilityMeasure (γ₂ ι):=by change IsProbabilityMeasure ((ProbabilityTheory.stdGaussian E).prod (ProbabilityTheory.stdGaussian E));infer_instance
  exact VisitGaussianClockInterpolate.packet (γ₂ ι) ρ Λ 192 _ c hrhosq hΛ (by positivity)
    K hK.1 HK.1 (read Q out p xgain b) hB.1 hB.2.1 N hΛ₀ hK.2 hB.2.2 P hPc hPpres hPd k order freq hn hord hfreq hcut u hu
end
end ColdStartV13.VisitGaussianPureRead
#print axioms ColdStartV13.VisitGaussianPureRead.actual

namespace ColdStartV13.VisitGaussianTerminalStencil
open Set Filter Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitClockCancellation
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitController
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem time_value (n:ℕ) (u:ℝ) (f:ℝ→E):
    ∑ i:Index n,value n u i • f (node n i)=QuadratureTensor.interpolate n f u:=by
  unfold QuadratureTensor.interpolate
  rw [gridRead_eq]
  exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>datumWeight n (fun j=>mode j u) i • f (node n i)) _

/-- For arbitrary clock time the *other* two coordinates of the native
spare derivative row are exactly grid nodes, even when u is not one. -/
theorem g_row {p:ℕ} (hp:1≤p) (u:ℝ) (f:Cube p→E):
    ∑j,gRate p u j • f j=
      ∑i,value ((2^p)^2) u i • (f (startIndex i)-f (outIndex i)):=by
  let n:=2^p
  let lo:Axis p:=0
  let hi:Axis p:=Fin.last _
  let mid:Axis p:=⟨n/2,Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
  have hn:0<n:=by dsimp [n];positivity
  have hl:node n lo=0:=by simp [lo,node,angle]
  have hh:node n hi=1:=last_node p
  have hm:node n mid=1/2:=mid_node hp
  have e(i:Clock p)(v z:Axis p):gRate p u (i,v,z)=
      (if v=lo ∧ z=mid then value (n^2) u i else 0)-
      (if v=hi ∧ z=mid then value (n^2) u i else 0):=by
    change value (n^2) u i*value n 0 v*value n (1/2) z - value (n^2) u i*value n 1 v*value n (1/2) z=_
    conv_lhs => rw [←hm,←hl,←hh]
    rw [value_at_node hn v lo,value_at_node hn v hi,value_at_node hn z mid]
    by_cases hv:v=lo <;> by_cases hz:z=mid <;> by_cases hw:v=hi <;> simp [hv,hz,hw]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [e,sub_smul,Finset.sum_sub_distrib]
  rw [smul_sub]
  change _=_ • f (i,lo,mid)-_ • f (i,hi,mid)
  congr 1 <;> simp only [ite_smul,zero_smul,ite_and] <;> simp [n]

theorem nodal (p:ℕ) (hp:1≤p) (u:ℝ) (f:Cube p→E) (A B:ℝ→E)
    (ha:∀i,f (startIndex i)=A (node ((2^p)^2) i)) (hb:∀i,f (outIndex i)=B (node ((2^p)^2) i)):
    ∑j,gRate p u j • f j=QuadratureTensor.interpolate ((2^p)^2) (fun t=>A t-B t) u:=by
  rw [g_row hp]
  simp_rw [ha,hb]
  exact time_value ((2^p)^2) u (fun t=>A t-B t)

/-- Exact dG stencil consistency at all true times, for arbitrary original
Gaussian tape and exact endpoint read φ(Ψ_u). No approximation on the
gain or angular axes is incurred in this *unperturbed* read. -/
theorem real_read {p:ℕ} (hp:1≤p) (u:ℝ) (f:Cube p→ℝ) (Q:ℝ→ℝ)
    (h:∀i,f (startIndex i)-f (outIndex i)=Q (node ((2^p)^2) i)):
    (∑j,((1/2:ℝ)*gRate p u j)*f j)-(1/2)*Q u=
      (1/2)*(QuadratureTensor.interpolate ((2^p)^2) Q u-Q u):=by
  have e:=g_row hp u f
  simp_rw [h] at e
  rw [time_value] at e
  change (∑j,((1/2:ℝ)*gRate p u j)*f j)-(1/2)*Q u=_
  simp_rw [mul_assoc]
  rw [←mul_sum]
  simp only [smul_eq_mul] at e
  rw [e];ring
end
end ColdStartV13.VisitGaussianTerminalStencil
#print axioms ColdStartV13.VisitGaussianTerminalStencil.nodal


