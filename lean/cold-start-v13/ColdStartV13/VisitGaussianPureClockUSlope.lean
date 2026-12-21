import ColdStartV13.VisitGaussianAnalyticStencil
import ColdStartV13.VisitGaussianTensorRMS
import ColdStartV13.VisitGaussianSliceEnvelope
import ColdStartV13.VisitClockCancellation
import ColdStartV13.VisitGaussianZeroMismatch
open Set Filter Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianSliceEnvelope
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianOperator
open scoped ContDiff Topology
open ColdStartV13.VisitGaussianClockInterpolate
namespace ColdStartV13.VisitGaussianClockSlopeInterpolate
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
    let D:=fun z=>derivWithin (fun t=>F t z) unit u-QuadratureTensor.interpolateSlope p (fun t=>F t z) u
    let DCT:=(2+slopeNorm p)*(2/((m-1:ℕ):ℝ)^(k+1))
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
    have h1(z:Ω):derivWithin (fun t=>F t z) unit u=J 1 u z:=
      (hd 0 u hu z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) u hu)
    have he:D=(fun z=>J 1 u z-QuadratureTensor.interpolateSlope p (fun t=>F t z) u):=by
      funext z;change derivWithin (fun t=>F t z) unit u-_=_;rw [h1]
    rw [he]
    apply ((Hc 1).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hu,trivial⟩)).sub
    change Continuous fun z=>QuadratureTensor.gridRead p _ (fun t=>F t z)
    simp only [VisitCoefficients.gridRead_eq]
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (hzu (node p i) (QuadratureError.node_mem_unitInterval p i))
  have he:D=(fun z=>J 1 u z-QuadratureTensor.interpolateSlope p (fun t=>F t z) u):=by
    funext z
    have h:derivWithin (fun t=>F t z) unit u=J 1 u z:=
      (hd 0 u hu z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1) u hu)
    exact congrArg (fun a:ℝ=>a-QuadratureTensor.interpolateSlope p (fun t=>F t z) u) h
  rw [he] at hD ⊢
  exact VisitGaussianSliceEnvelopeSlope.slope μ J k p m hp0 hm hfreq ht hd hj _ _
    (hprice (k+3) (by omega)) (hprice (k+4) hpar) hu hD.aestronglyMeasurable
end
end ColdStartV13.VisitGaussianClockSlopeInterpolate
#print axioms ColdStartV13.VisitGaussianClockSlopeInterpolate.packet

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
namespace ColdStartV13.VisitGaussianPureClockSlope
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
        let D:=fun z=>derivWithin (fun t=>G t z) unit u-QuadratureTensor.interpolateSlope order (fun v=>G v z) u
        let A:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
        let dct:=(2+QuadratureTensor.slopeNorm order)*(2/((freq-1:ℕ):ℝ)^(k+1))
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
  exact VisitGaussianClockSlopeInterpolate.packet (γ₂ ι) ρ Λ 192 _ c hrhosq hΛ (by positivity)
    K hK.1 HK.1 (read Q out p xgain b) hB.1 hB.2.1 N hΛ₀ hK.2 hB.2.2 P hPc hPpres hPd k order freq hn hord hfreq hcut u hu
end
end ColdStartV13.VisitGaussianPureClockSlope
#print axioms ColdStartV13.VisitGaussianPureClockSlope.actual


open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.Quadrature
open ColdStartV13.QuadratureError ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockPairLaw
open ColdStartV13.VisitGaussianActualSpareRead ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowVolterra
open ColdStartV13.VisitCoefficientLightOrbitUnique ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularProductDiv
open ColdStartV13.RegSpacePathForces ColdStartV13.RegSpaceForceIdentity ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianSameOrbitClockSlope
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

theorem interpolateSlope_eq (m:ℕ) (f g:ℝ→ℝ) (h:∀v∈unit,f v=g v) (x:ℝ):
    interpolateSlope m f x=interpolateSlope m g x:=by
  simp only [interpolateSlope,VisitCoefficients.gridRead_eq]
  refine sum_congr rfl (fun j hj=>?_ )
  rw [h _ (node_mem_unitInterval m j)]

private theorem interpolateSlope_neg (m:ℕ) (f:ℝ→ℝ) (x:ℝ):
    interpolateSlope m (fun v=>-f v) x= -interpolateSlope m f x:=by
  simp only [interpolateSlope,VisitCoefficients.gridRead_eq,smul_neg,Finset.sum_neg_distrib]

/- The strict all-order u clock estimate is transferred to the identical
native signed rectangular cube. Physical uniqueness, not a new tape or
an admissibility predicate, is used to identify the selected Ψ. -/
theorem actual {U:E→ℝ} {κ a r s t θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (x:E) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| * a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (ht:0≤t) (htb:t<b) (hθ:|θ|<b)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ y w,A 0 θ y w=w)
    (hAt:∀u∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀y z,HasDerivAt (fun v=>A v θ' y z)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (r*Real.sqrt (1-u^2-θ'^2)) (y+(r*u) • A u θ' y z)) u)
    (φ:E≃E) (Ψ:ℝ→E×E→E×E)
    (hS:ode U a r s (fun y v=>A v 0 y.1 y.2)) (hφ:∀w,φ w=A s 0 x w)
    (h₀:∀z,Ψ 0 z=z) (hΨ:∀u∈unit,∀z,HasDerivAt (fun v=>Ψ v z)
      (vector U a r s x δ (fun y v=>A v 0 y.1 y.2) φ (Ψ u z)) u)
    (i:ι) (L k order freq:ℕ) (hord:0<order) (hfreq:freq≤order+1) (hcut:2*(k+4)≤freq)
    (Λ:ℝ) (hΛ:1≤Λ) (hΛ₀:(N:ℝ)≤Λ) (hn:2*(k+4)+1≤N) (hN:N≤2*L)
    (hΛK:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ)
    (hΛB:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ)
    (hradii:Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2))
    (u:ℝ) (hu:u∈unit):
    let F:=scaledPotential U a
    let ρ:=Real.sqrt (1-s^2)/2
    let q:=fun v z=>orderedForce A (meanForce (gibbs F) F) r x (Ψ v z).1 (Ψ v z).2 t θ i
    let D:=fun z=>derivWithin (fun v=>q v z) unit u-interpolateSlope order (fun v=>q v z) u
    let C:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
    let dct:=(2+slopeNorm order)*(2/((freq-1:ℕ):ℝ)^(k+1))
    MemLp D 2 (γ₂ ι) ∧ (∫z,(D z)^2 ∂γ₂ ι)≤ dct^2*
      (2*VisitGaussianClockInterpolate.Kprice Λ 192 C (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 C (k+4)):=by
  intro F ρ q D C dct
  obtain ⟨S,ψ,hψ,hS',Φ,hΦ₀,hΦ⟩:=VisitGaussianPureClockSlope.actual hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall x
    N δ ha1 grade hsm hd Y Q hY hQ (r⁻¹ • x) none 1 (none,i) 0 L k order freq hord hfreq hcut Λ hΛ hΛ₀ hn hN hΛK hΛB hradii
  have huniq:=physical_unique hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
    (fun y v=>A v 0 y.1 y.2) S φ ψ Ψ Φ hS hφ hS' hψ h₀ hΦ₀ hΨ (fun v hv=> (hΦ v hv).2.1)
  have hEq(v)(hv:v∈unit)(z:E×E):
      read Q none 1 (r⁻¹ • x) (none,i) (join (Φ v z))=q v z:=by
    rw [←huniq.2 v hv]
    rw [VisitGaussianClockForce.read,packed_join]
    change (includeBlock none (extend (Q (packed (r⁻¹ • x) (Ψ v z).1 (Ψ v z).2)) 1)) (none,i)=_
    simp only [includeBlock_apply,ite_true]
    let w:=Ψ v z
    let a':=packed (r⁻¹ • x) w.1 w.2
    change Q a' (projIcc (0:ℝ) 1 zero_le_one 1) i=_
    have he:projIcc (0:ℝ) 1 zero_le_one 1=⟨1,by norm_num⟩:=projIcc_of_mem _ (by norm_num)
    rw [he,(VisitGaussianInteriorTrueForce.center hk ha hr hr1 ht htb hθ hU hsc hLip x₀ hmode hd x w.1 w.2 A hA₀ hAt _ _ (hY a') (hQ a')).2]
  have e:(fun z=>derivWithin (fun v=>0-read Q none 1 (r⁻¹ • x) (none,i) (join (Φ v z))) unit u-
      interpolateSlope order (fun v=>0-read Q none 1 (r⁻¹ • x) (none,i) (join (Φ v z))) u)=-D:=by
    funext z
    have e(v)(hv:v∈unit):0-read Q none 1 (r⁻¹ • x) (none,i) (join (Φ v z))=-q v z:=by
      rw [hEq v hv z,zero_sub]
    rw [derivWithin_congr e (e u hu),derivWithin.fun_neg,interpolateSlope_eq order _ (fun v=>-q v z) e,interpolateSlope_neg]
    change -derivWithin (fun v=>q v z) unit u-(-interpolateSlope order (fun v=>q v z) u)=
      -(derivWithin (fun v=>q v z) unit u-interpolateSlope order (fun v=>q v z) u)
    ring
  have h:=(hΦ u hu).2.2
  dsimp only at h
  refine ⟨?_,?_⟩
  · have he:=h.1;rw [e] at he;simpa only [neg_neg] using he.neg
  · simpa only [congrFun e,Pi.neg_apply,even_two.neg_pow] using h.2
end
end ColdStartV13.VisitGaussianSameOrbitClockSlope
#print axioms ColdStartV13.VisitGaussianSameOrbitClockSlope.actual

