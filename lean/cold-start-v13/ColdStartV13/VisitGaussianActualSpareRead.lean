import ColdStartV13.VisitGaussianScalarEndpoints
import ColdStartV13.VisitGaussianPureRead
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
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianTerminalStencil
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitController ColdStartV13.VisitClockCancellation
namespace ColdStartV13.VisitGaussianActualSpareRead
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)

omit [DecidableEq ι] in
theorem packed_join (x:E) (z:E×E):
    includeBlock none x+twoBlocks (VisitGaussianClockPairLaw.join z)=packed x z.1 z.2:=by
  apply PiLp.ext
  rintro ⟨o,i⟩
  cases o with
  | none=>simp [packed,twoBlocks,PiLp.add_apply]
  | some b=>cases b <;> simp [packed,twoBlocks,VisitGaussianClockPairLaw.join,PiLp.add_apply]

omit [DecidableEq ι] in
theorem endpoint {U:E→ℝ} {κ a r s:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0≤s) (hd:s^2<1) (x:E) (Y Q:X→Path)
    (hY:∀p,Y p=affine r s 0 p+orderedOp r s 0 (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r s 0 u) (Y p u))
    (S:(E×E)→ℝ→E) (hS:∀p,S p 0=p.2 ∧ ∀v∈Icc 0 s,HasDerivWithinAt (S p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 v (S p v)) (Icc 0 s) v)
    (z:E×E) (i:ι):
    read Q none 1 (r⁻¹ • x) (none,i) (VisitGaussianClockPairLaw.join z)=
      axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x s (S (x,z.1) s) i:=by
  let y:E:=r⁻¹ • x
  have hyr:r • y=x:=by simp [y,smul_smul,hr.ne']
  let p:=packed y z.1 z.2
  have hSS:=hS (r • y,z.1)
  have hh:=VisitGaussianScalarEndpoints.horizontal hk ha hr hr1 hU hsc hLip x₀ hmode hs hd y z.1 z.2 (Y p) (Q p) (hY p) (hQ p) (S (r • y,z.1)) hSS.1 hSS.2
  rw [hyr] at hh
  change (includeBlock none (extend (Q (includeBlock none y+twoBlocks (VisitGaussianClockPairLaw.join z))) 1)) (none,i)=_
  rw [packed_join];simp only [includeBlock_apply,ite_true]
  change Q p (projIcc (0:ℝ) 1 zero_le_one 1) i=_
  have he:projIcc (0:ℝ) 1 zero_le_one 1=⟨1,by norm_num⟩:=projIcc_of_mem _ (by norm_num)
  rw [he,hh]

omit [DecidableEq ι] in
theorem interpolate_coord (n:ℕ) (f:ℝ→E) (u:ℝ) (i:ι):
    interpolate n f u i=interpolate n (fun t=>f t i) u:=by
  rw [←time_value,←time_value]
  let π:E→L[ℝ]ℝ:=EuclideanSpace.proj i
  change π (∑j,value n u j • f (node n j))=_
  simp only [map_sum,map_smul]
  rfl

omit [DecidableEq ι] in
theorem vector_price {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (D:Ω→E) (C:ℝ)
    (h:∀i,MemLp (fun z=>D z i) 2 μ ∧ (∫z,(D z i)^2 ∂μ)≤C):
    (∫z,‖D z‖^2 ∂μ)≤(Fintype.card ι:ℝ)*C:=by
  have hn:(fun z=>‖D z‖^2)=(fun z=>∑i,(D z i)^2):=funext (fun _=>EuclideanSpace.real_norm_sq_eq _)
  rw [hn,integral_finsetSum univ (fun i _=>(h i).1.integrable_sq)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>(h i).2)

omit [DecidableEq ι] in
theorem native_error {p:ℕ} (hp:1≤p) (u:ℝ) (T:Cube p→E) (R:ℝ→E)
    (h:∀i,T (startIndex i)-T (outIndex i)=R (node ((2^p)^2) i)):
    (∑j,((1/2:ℝ)*gRate p u j) • T j)-(1/2:ℝ) • R u=
      (-1/2:ℝ) • (R u-interpolate ((2^p)^2) R u):=by
  have he:=g_row hp u T
  simp_rw [h] at he
  rw [time_value] at he
  simp_rw [mul_smul]
  rw [←Finset.smul_sum,he]
  module
theorem actual {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (x:E) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (Y Q:X→Path)
    (hY:∀p,Y p=affine r s 0 p+orderedOp r s 0 (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r s 0 u) (Y p u))
    (L k p freq:ℕ) (hpGrid:1≤p) (hfreq:freq≤(2^p)^2+1) (hcut:2*(k+4)≤freq) (Λ:ℝ)
    (hΛ:1≤Λ) (hΛ₀:(N:ℝ)≤Λ) (hn:2*(k+4)+1≤N) (hN:N≤2*L)
    (hΛK:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ)
    (hΛB:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let ρ:=Real.sqrt (1-s^2)/2
    ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ y,S y 0=y.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S y)
        (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun y:E×E=>δ • (M y.1 y.2,meanForce μ F r x-axisForce μ F r x s (φ y.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ ι) (γ₂ ι) ∧ (∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let R:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let D:=fun z=>R u z-interpolate ((2^p)^2) (fun v=>R v z) u
        let A:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
        let dct:=(1+valueNorm ((2^p)^2))*(2/((freq-1:ℕ):ℝ)^(k+1))
        let C:=(Fintype.card ι:ℝ)*(dct^2*(2*VisitGaussianClockInterpolate.Kprice Λ 192 A (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 A (k+4)))
        (∫z,‖D z‖^2 ∂γ₂ ι)≤C ∧ ∀T:Cube p→(E×E)→E,
          (∀i z,T (startIndex i) z-T (outIndex i) z=R (node ((2^p)^2) i) z)→
          (∫z,‖(∑j,((1/2:ℝ)*gRate p u j) • T j z)-(1/2:ℝ) • R u z‖^2 ∂γ₂ ι)≤(1/4)*C:=by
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
  refine ⟨S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨hp u hu,hdψ u hu,?_⟩⟩
  intro R D A dct C
  let _:IsProbabilityMeasure (γ₂ ι):=by change IsProbabilityMeasure ((ProbabilityTheory.stdGaussian E).prod (ProbabilityTheory.stdGaussian E));infer_instance
  have hss:s^2<1:=by linarith only [hh]
  have hd:s^2+(0:ℝ)^2<1:=by simpa using hss
  have hrad:ρ≤Real.sqrt (1-s^2-0^2):=by simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero];dsimp [ρ];linarith [Real.sqrt_nonneg (1-s^2)]
  have er(i:ι)(v:ℝ)(z:E×E):
      R v z i=(meanForce μ F r x) i-read Q none 1 (r⁻¹ • x) (none,i) (P v z):=by
    change (meanForce μ F r x) i-(axisForce μ F r x s (φ (Ψ v z).1)) i=_
    rw [hφ, endpoint hk ha hr hr1 hU hsc hLip x₀ hmode hs.le hss x Y Q hY hQ S hS (Ψ v z) i]
  have hcoord(i:ι):MemLp (fun z=>D z i) 2 (γ₂ ι) ∧
      (∫z,(D z i)^2 ∂γ₂ ι)≤dct^2*(2*VisitGaussianClockInterpolate.Kprice Λ 192 A (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 A (k+4)):=by
    let f:=read Q none 1 (r⁻¹ • x) (none,i)
    let c:=(meanForce μ F r x) i
    have hB:=read_data hk ha hr hr1 hsm hU hsc hLip x₀ hmode hd Y Q hY hQ none 1 (r⁻¹ • x) L N Λ ρ hll hρ hrad hN hΛB (none,i)
    have H:=VisitGaussianClockInterpolate.packet (γ₂ ι) ρ Λ 192 _ c hrhosq hΛ (by positivity)
      K hK.1 HK.1 f hB.1 hB.2.1 N hΛ₀ hK.2 hB.2.2 P hPc hPpres hPd k ((2^p)^2) freq hn (by positivity) hfreq hcut u hu
    let d:=fun z=>(c-f (P u z))-interpolate ((2^p)^2) (fun t=>c-f (P t z)) u
    have e:(fun z=>D z i)=d:=by
      funext z
      change R u z i-interpolate ((2^p)^2) (fun t=>R t z) u i=_
      rw [interpolate_coord];simp_rw [er i];rfl
    refine ⟨e.symm ▸ H.1,?_⟩
    have he(z):(D z i)^2=(d z)^2:=congrArg (fun y:ℝ=>y^2) (congrFun e z)
    simp_rw [he];exact H.2
  have hv:(∫z,‖D z‖^2 ∂γ₂ ι)≤C:=vector_price (γ₂ ι) D _ hcoord
  refine ⟨hv,?_⟩
  intro T hT
  have e:(fun z=>‖(∑j,((1/2:ℝ)*gRate p u j) • T j z)-(1/2:ℝ) • R u z‖^2)=(fun z=>(1/4:ℝ)*‖D z‖^2):=by
    funext z
    rw [native_error hpGrid u (fun j=>T j z) (fun v=>R v z) (fun i=>hT i z)]
    change ‖(-1/2:ℝ) • D z‖^2=_
    rw [norm_smul,Real.norm_eq_abs,mul_pow];norm_num
  rw [e,integral_const_mul];exact mul_le_mul_of_nonneg_left hv (by norm_num)
end
end ColdStartV13.VisitGaussianActualSpareRead
#print axioms ColdStartV13.VisitGaussianActualSpareRead.endpoint
#print axioms ColdStartV13.VisitGaussianActualSpareRead.actual
