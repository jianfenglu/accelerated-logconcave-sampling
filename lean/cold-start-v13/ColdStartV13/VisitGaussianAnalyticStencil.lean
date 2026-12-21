import ColdStartV13.VisitGaussianNativeTensorRows
import ColdStartV13.VisitCoefficientLightOrbitUnique
import ColdStartV13.VisitFreshOrderedLaw
import ColdStartV13.VisitFreshQuantAngle
import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.GainForwardClock
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.VisitGaussianPureRead
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ColdStartV13.VisitGaussianHorizontalGraded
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
namespace ColdStartV13.VisitGaussianSameOrbitClockSlice
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)

theorem interpolate_eq (m:ℕ) (f g:ℝ→ℝ) (h:∀v∈unit,f v=g v) (x:ℝ):
    interpolate m f x=interpolate m g x:=by
  simp only [interpolate,VisitCoefficients.gridRead_eq]
  refine sum_congr rfl (fun j hj=>?_ )
  rw [h _ (node_mem_unitInterval m j)]

private theorem interpolate_neg (m:ℕ) (f:ℝ→ℝ) (x:ℝ):
    interpolate m (fun v=>-f v) x= -interpolate m f x:=by
  simp only [interpolate,VisitCoefficients.gridRead_eq,smul_neg,Finset.sum_neg_distrib]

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
    let D:=fun z=>q u z-interpolate order (fun v=>q v z) u
    let C:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
    let dct:=(1+valueNorm order)*(2/((freq-1:ℕ):ℝ)^(k+1))
    MemLp D 2 (γ₂ ι) ∧ (∫z,(D z)^2 ∂γ₂ ι)≤ dct^2*
      (2*VisitGaussianClockInterpolate.Kprice Λ 192 C (k+3)+VisitGaussianClockInterpolate.Kprice Λ 192 C (k+4)):=by
  intro F ρ q D C dct
  obtain ⟨S,ψ,hψ,hS',Φ,hΦ₀,hΦ⟩:=VisitGaussianPureRead.actual hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall x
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
  have e:(fun z=> (0-read Q none 1 (r⁻¹ • x) (none,i) (join (Φ u z)))-
      interpolate order (fun v=>0-read Q none 1 (r⁻¹ • x) (none,i) (join (Φ v z))) u)=-D:=by
    funext z
    rw [hEq u hu z,interpolate_eq order _ (fun v=>-q v z)
      (fun v hv=>by rw [hEq v hv z,zero_sub]),interpolate_neg]
    change 0-q u z-(-interpolate order (fun v=>q v z) u)=-(q u z-interpolate order (fun v=>q v z) u)
    ring
  have h:=(hΦ u hu).2.2
  dsimp only at h
  refine ⟨?_,?_⟩
  · have he:=h.1;rw [e] at he;simpa only [neg_neg] using he.neg
  · simpa only [congrFun e,Pi.neg_apply,even_two.neg_pow] using h.2
end
end ColdStartV13.VisitGaussianSameOrbitClockSlice
#print axioms ColdStartV13.VisitGaussianSameOrbitClockSlice.actual

open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianIntegratedError
open ColdStartV13.VisitCoefficientGaussianPrimitive
namespace ColdStartV13.VisitGaussianDoubleError
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem integral_cont {F:ℝ→ℝ→E}
    (hF:ContinuousOn (Function.uncurry F) (unit ×ˢ unit)):
    ContinuousOn (fun u=>∫v in (0:ℝ)..(1:ℝ),F u v) unit:=by
  let ν:Measure ℝ:=volume.restrict (Ioc (0:ℝ) 1)
  have he(u): (∫v in (0:ℝ)..(1:ℝ),F u v)=(∫v,F u v ∂ν):=intervalIntegral.integral_of_le zero_le_one
  simp_rw [he]
  intro u hu
  have ht:∀ᶠ v in 𝓝[unit] u,v∈unit:=self_mem_nhdsWithin
  have ha:∀ᵐ v ∂ν,v∈unit:=(ae_restrict_mem measurableSet_Ioc).mono Ioc_subset_Icc_self
  have hC (t:ℝ)(ht:t∈unit):ContinuousOn (F t) unit:=by
    let g:=fun v:ℝ=>(t,v)
    exact hF.comp (show Continuous g from continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨ht,hv⟩)
  have hFC(v:ℝ)(hv:v∈unit):ContinuousOn (fun t=>F t v) unit:=by
    let g:=fun t:ℝ=>(t,v)
    exact hF.comp (show Continuous g from continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,hv⟩)
  let S:=unit ×ˢ unit
  have hS:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,hP⟩:=hS.exists_isMaxOn (show S.Nonempty from ⟨(u,u),hu,hu⟩) hF.norm
  exact tendsto_integral_filter_of_dominated_convergence (μ:=ν) (fun _=>‖F p.1 p.2‖)
    (ht.mono (fun t h=>((hC t h).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    (ht.mono (fun t h=>ha.mono (fun v hv=>hP (show (t,v)∈S from ⟨h,hv⟩)))) (integrable_const _)
    (ha.mono (fun v hv=>hFC v hv u hu))

omit [CompleteSpace E] in
theorem measured {F:ℝ→Ω→E}
    (hFc:∀noise,ContinuousOn (fun v=>F v noise) unit) (hm:∀v∈unit,Measurable (F v)):
    Measurable (fun noise=>∫v in (0:ℝ)..(1:ℝ),F v noise):=by
  let T:=fun s:ℝ=>(clip s:ℝ)
  have hT:Continuous T:=continuous_subtype_val.comp (continuous_projIcc (h:=show (0:ℝ)≤1 by norm_num))
  have hTI(t):T t∈unit:=(clip t).property
  have hTE(t)(ht:t∈unit):T t=t:=by simp [T,clip,projIcc_of_mem zero_le_one ht]
  let G:=fun (p:ℝ×Ω)=>F (T p.1) p.2
  have hM:Measurable G:=measurable_uncurry_of_continuous_of_measurable
    (fun noise=>(hFc noise).comp_continuous hT hTI) (fun v=>hm _ (hTI v))
  have e:(fun noise=>∫v in (0:ℝ)..(1:ℝ),F v noise)=(fun noise=>∫v,G (v,noise) ∂(volume.restrict (Ioc (0:ℝ) 1))):=by
    funext noise
    rw [←intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le zero_le_one] at hv
    simp only [G,hTE v hv]
  rw [e]
  exact (hM.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem weighted (μ:Measure Ω) [SFinite μ] (F:ℝ→ℝ→Ω→E) (w:ℝ→ℝ) {W B:ℝ}
    (hW:0≤W) (hB:0≤B) (hw:ContinuousOn w unit) (hwB:∀t∈unit,|w t|≤W)
    (hFc:∀noise,ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2 noise) (unit ×ˢ unit))
    (hFm:∀u∈unit,∀v∈unit,Measurable (F u v))
    (hM:∀u∈unit,∀v∈unit,MemLp (F u v) 2 μ ∧ VisitRMS.rms μ (F u v)≤B)
    (u:ℝ) (hu:u∈unit):
    let D:=fun noise=>∫t in (0:ℝ)..u,∫x in (0:ℝ)..(1:ℝ),w x • F t x noise
    MemLp D 2 μ ∧ VisitRMS.rms μ D≤W*B:=by
  intro D
  let G:=fun t noise=>∫x in (0:ℝ)..(1:ℝ),w x • F t x noise
  have hGcont(noise:Ω):ContinuousOn (fun t=>G t noise) unit:=by
    apply integral_cont
    exact (hw.comp continuous_snd.continuousOn (fun _ h=>h.2)).smul (hFc noise)
  have hSc(t:ℝ)(ht:t∈unit)(noise:Ω):ContinuousOn (fun x=>F t x noise) unit:=by
    let g:=fun v:ℝ=>(t,v)
    exact (hFc noise).comp (show Continuous g from continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨ht,hv⟩)
  have hGm(t:ℝ)(ht:t∈unit):Measurable (G t):=measured
    (fun noise=>hw.smul (hSc t ht noise)) (fun v hv=>(hFm t ht v hv).const_smul _)
  have hGt(t:ℝ)(ht:t∈unit):MemLp (G t) 2 μ ∧ VisitRMS.rms μ (G t)≤W*B:=by
    simpa only [G,one_mul] using VisitGaussianIntegratedError.weighted μ (F t) w W B hB hW hw hwB (hM t ht)
      (hSc t ht) (hFm t ht) 1 (show (1:ℝ)∈unit by norm_num [unit])
  have H:=VisitGaussianIntegratedError.weighted μ G (fun _=>1) 1 (W*B) (mul_nonneg hW hB) zero_le_one continuousOn_const
    (fun _ _=>by norm_num) hGt hGcont hGm u hu
  refine ⟨?_,?_⟩
  · simpa only [D,G,one_smul] using H.1
  · have hb:VisitRMS.rms μ D≤u*(W*B):=by simpa only [D,G,one_smul,one_mul] using H.2
    exact hb.trans (mul_le_of_le_one_left (mul_nonneg hW hB) hu.2)
end
end ColdStartV13.VisitGaussianDoubleError
#print axioms ColdStartV13.VisitGaussianDoubleError.weighted

open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianIntegratedError
namespace ColdStartV13.VisitGaussianStencilError
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/- Gaussian row loss AFTER cancellation, with no unpriced term from the
actual posterior force. The four tolerances are for distinct continuous
interpolant errors: D, signed midpoint D, spare clock, vertical primitive. -/
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem after_cancel (μ:Measure Ω) {r δ ψ eD eS eT eZ:ℝ}
    (hr:0≤r) (hδ:0≤δ) (hψ:0<ψ)
    (D1 D0 Dv S Tg Zg Zm:Ω→E)
    (hD1:MemLp D1 2 μ ∧ VisitRMS.rms μ D1≤eD)
    (hD0:MemLp D0 2 μ ∧ VisitRMS.rms μ D0≤eD)
    (hDv:MemLp Dv 2 μ ∧ VisitRMS.rms μ Dv≤eD)
    (hS:MemLp S 2 μ ∧ VisitRMS.rms μ S≤eS)
    (hT:MemLp Tg 2 μ ∧ VisitRMS.rms μ Tg≤eT)
    (hZg:MemLp Zg 2 μ ∧ VisitRMS.rms μ Zg≤eZ)
    (hZm:MemLp Zm 2 μ ∧ VisitRMS.rms μ Zm≤eZ):
    let W:=r • (D1-D0-Dv)-(δ/ψ) • S
    let G:=δ • Tg+(r*ψ) • (Zg-Zm)
    (MemLp W 2 μ ∧ VisitRMS.rms μ W≤(3*r)*eD+(δ/ψ)*eS) ∧
    (MemLp G 2 μ ∧ VisitRMS.rms μ G≤δ*eT+(2*r*ψ)*eZ):=by
  intro W G
  have mD:MemLp (D1-D0-Dv) 2 μ:=(hD1.1.sub hD0.1).sub hDv.1
  have mZ:MemLp (Zg-Zm) 2 μ:=hZg.1.sub hZm.1
  have D:VisitRMS.rms μ (D1-D0-Dv)≤3*eD:=
    (VisitRMS.rms_sub_le μ (hD1.1.sub hD0.1) hDv.1).trans ((add_le_add
      ((VisitRMS.rms_sub_le μ hD1.1 hD0.1).trans (add_le_add hD1.2 hD0.2)) hDv.2).trans_eq (by ring))
  have Z:VisitRMS.rms μ (Zg-Zm)≤2*eZ:=
    (VisitRMS.rms_sub_le μ hZg.1 hZm.1).trans ((add_le_add hZg.2 hZm.2).trans_eq (by ring))
  refine ⟨⟨(mD.const_smul r).sub (hS.1.const_smul _),?_⟩,
          ⟨(hT.1.const_smul _).add (mZ.const_smul _),?_⟩⟩
  · have H:=VisitRMS.rms_sub_le μ (mD.const_smul r) (hS.1.const_smul (δ/ψ))
    rw [VisitRMS.rms_smul,VisitRMS.rms_smul,abs_of_nonneg hr,abs_of_nonneg (div_nonneg hδ hψ.le)] at H
    exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left D hr) (mul_le_mul_of_nonneg_left hS.2 (div_nonneg hδ hψ.le))).trans_eq (by ring))
  · have H:=VisitRMS.rms_add_le μ (hT.1.const_smul δ) (mZ.const_smul (r*ψ))
    rw [VisitRMS.rms_smul,VisitRMS.rms_smul,abs_of_nonneg hδ,abs_of_nonneg (mul_nonneg hr hψ.le)] at H
    exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left hT.2 hδ)
        (mul_le_mul_of_nonneg_left Z (mul_nonneg hr hψ.le))).trans_eq (by ring))

theorem horizontal (μ:Measure Ω) [SFinite μ] (p:ℕ) (R L:ℝ) (hL:0≤L)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L)
    (Δ:ℝ→ℝ→ℝ→Ω→E) (B:ℝ) (hB:0≤B)
    (hΔ:∀u∈unit,∀v∈unit,∀z∈unit,MemLp (Δ u v z) 2 μ ∧ VisitRMS.rms μ (Δ u v z)≤B)
    (hΔc:∀u∈unit,∀z∈unit,∀noise,ContinuousOn (fun v=>Δ u v z noise) unit)
    (hΔm:∀u∈unit,∀v∈unit,∀z∈unit,Measurable (Δ u v z))
    (u v z:ℝ) (hu:u∈unit) (hv:v∈unit) (hz:z∈unit):
    let D:=fun noise=>∫t in (0:ℝ)..v,gradeWeight p R t • Δ u t z noise
    MemLp D 2 μ ∧ VisitRMS.rms μ D≤L*B:=by
  intro D
  obtain ⟨h₀,h₁⟩:=weighted μ (fun t=>Δ u t z) (gradeWeight p R) L B hB hL
    (grade_cont p R).continuousOn (fun t ht=>grade_bound hα ht)
    (fun v hv=>hΔ u hu v hv z hz) (hΔc u hu z hz) (fun v hv=>hΔm u hu v hv z hz) v hv
  exact ⟨h₀,h₁.trans (mul_le_of_le_one_left (mul_nonneg hL hB) hv.2)⟩
end
end ColdStartV13.VisitGaussianStencilError
#print axioms ColdStartV13.VisitGaussianStencilError.after_cancel
#print axioms ColdStartV13.VisitGaussianStencilError.horizontal

open Set Finset MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianNativeTensorRows


open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleRead ColdStartV13.ForceMixing
namespace ColdStartV13.VisitGaussianGradedMaterialJet
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => ℝ×E×E

def raw (f:ℝ→E→E) (p:ℕ) (r R θ:ℝ) (z:X):E:=
  f (r*Real.sqrt (1-(time p R z.1)^2-θ^2)) (z.2.1+(r*time p R z.1) • z.2.2)

def field (f:ℝ→E→E) (p:ℕ) (r R θ:ℝ) (z:X):X:=
  (1,(0,(-r*gradeWeight p R z.1) • raw f p r R θ z))

def jet (f:ℝ→E→E) (p:ℕ) (r R θ:ℝ):ℕ→X→E
 | 0=>raw f p r R θ
 | n+1=>fun z=>fderiv ℝ (jet f p r R θ n) z (field f p r R θ z)

def dom (p:ℕ) (R θ:ℝ):Set X:={z|0<1-(time p R z.1)^2-θ^2}

theorem smooth {p:ℕ} {r R θ:ℝ} {f:ℝ→E→E} (hr:0<r)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ)):
    ∀n,ContDiffOn ℝ ∞ (jet f p r R θ n) (dom p R θ):=by
  let S:=dom (ι:=ι) p R θ
  have hS:IsOpen S:=isOpen_lt continuous_const (show Continuous (fun z:X=>1-(time p R z.1)^2-θ^2) by unfold time;fun_prop)
  have hz:ContDiff ℝ ∞ (fun z:X=>1-(time p R z.1)^2-θ^2):=by unfold time;fun_prop
  have hwidth:ContDiffOn ℝ ∞ (fun z:X=>r*Real.sqrt (1-(time p R z.1)^2-θ^2)) S:=
    contDiffOn_const.mul (hz.contDiffOn.sqrt (fun a ha=>ne_of_gt ha))
  have hobs:ContDiff ℝ ∞ (fun z:X=>z.2.1+(r*time p R z.1) • z.2.2):=by unfold time;fun_prop
  have hR:ContDiffOn ℝ ∞ (raw f p r R θ) S:=hf.comp (hwidth.prodMk hobs.contDiffOn)
    (fun z hz=>⟨mul_pos hr (Real.sqrt_pos.2 hz),mem_univ _⟩)
  have hg:ContDiff ℝ ∞ (fun z:X=>(-r*gradeWeight p R z.1)):=by unfold gradeWeight;fun_prop
  have hV:ContDiffOn ℝ ∞ (field f p r R θ) S:=contDiffOn_const.prodMk
    (contDiffOn_const.prodMk (hg.contDiffOn.smul hR))
  intro n
  induction n with
  | zero=>exact hR
  | succ n ih=>
    intro z hz
    have hAt:ContDiffAt ℝ ∞ (jet f p r R θ n) z:=ih.contDiffAt (hS.mem_nhds hz)
    have hfDer:ContDiffAt ℝ ∞ (fderiv ℝ (jet f p r R θ n)) z:=hAt.fderiv_right (m:=∞) (by simp)
    exact (hfDer.clm_apply (hV.contDiffAt (hS.mem_nhds hz))).contDiffWithinAt

theorem profiles {p:ℕ} {r R θ:ℝ} {f:ℝ→E→E} (hr:0<r)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ))
    (x:E) (S:ℝ→E)
    (hS:∀v∈unit,HasDerivAt S ((-r*gradeWeight p R v) • raw f p r R θ (v,x,S v)) v)
    (hD:∀v∈unit,(v,x,S v)∈dom p R θ):
    ∀n v,v∈unit→HasDerivAt (fun a=>jet f p r R θ n (a,x,S a)) (jet f p r R θ (n+1) (v,x,S v)) v:=by
  intro n v hv
  let P:=fun v:ℝ=>(v,x,S v)
  have hop:IsOpen (dom (ι:=ι) p R θ):=isOpen_lt continuous_const
    (show Continuous (fun z:X=>1-(time p R z.1)^2-θ^2) by unfold time;fun_prop)
  have hF:ContDiffAt ℝ ∞ (jet f p r R θ n) (P v):=(smooth hr hf n).contDiffAt (hop.mem_nhds (hD v hv))
  have hd:HasDerivAt P (field f p r R θ (P v)) v:=
    (hasDerivAt_id v).prodMk ((hasDerivAt_const v x).prodMk (hS v hv))
  exact (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd

theorem physical {p:ℕ} {r R θ:ℝ} {f:ℝ→E→E} (hr:0<r)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ))
    (A:ℝ→ℝ→E→E→E) (x w g:E)
    (hA:∀v∈unit,∀x w:E,HasDerivAt (fun t=>A t θ x w)
      ((-r) • f (r*Real.sqrt (1-(time p R v)^2-θ^2)) (x+(r*time p R v) • A (time p R v) θ x w)) (time p R v))
    (hD:∀v∈unit,0<1-(time p R v)^2-θ^2):
    let y:=GainAngleRead.shiftedCenter A r x g θ
    let S:=fun v=>A (time p R v) θ y w
    let J:=fun n v=>jet f p r R θ n (v,y,S v)
    (∀v,J 0 v=orderedForce A f r x w g (time p R v) θ) ∧
    (∀n v,v∈unit→HasDerivAt (J n) (J (n+1) v) v) ∧
    ∀n v,v∈unit→iteratedDerivWithin n (J 0) unit v=J n v:=by
  intro y S J
  refine ⟨fun _=>rfl,?_⟩
  have hS(v)(hv:v∈unit):HasDerivAt S ((-r*gradeWeight p R v) • raw f p r R θ (v,y,S v)) v:=by
    have h:=(hA v hv y w).scomp v (grade_deriv p R v)
    change HasDerivAt S _ v at h
    simpa only [raw,S,smul_smul,mul_comm (gradeWeight p R v) (-r)] using h
  have H:=profiles hr hf y S hS (fun v hv=>hD v hv)
  exact ⟨H,VisitGaussianInitialSignedDonor.tower (J 0) J (fun _ _=>rfl) H⟩
end
end ColdStartV13.VisitGaussianGradedMaterialJet
#print axioms ColdStartV13.VisitGaussianGradedMaterialJet.physical

open Set Filter Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
namespace ColdStartV13.VisitGaussianDCTContinuity
noncomputable section
variable {E W:Type*} [TopologicalSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem simple_read (n:ℕ) (a:W→ℕ→ℝ) (f:ℝ→W→E)
    (ha:∀ j,Continuous (fun x=>a x j)) (hf:∀t,Continuous (f t)):
    Continuous (fun x=>gridRead n (a x) (fun t=>f t x)):=by
  unfold gridRead
  apply continuous_finsetSum
  intro j hj
  apply (ha j).smul
  apply continuous_const.smul
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.smul (hf _)

theorem value (p q m:ℕ) (F:ℝ→ℝ→ℝ→E):
    Continuous (fun x:ℝ×ℝ×ℝ=>interpolateCube p q m F x.1 x.2.1 x.2.2):=by
  simp only [interpolateCube,interpolateUV,interpolate]
  have hm(j:ℕ):Continuous (mode j):=continuous_iff_continuousAt.2 fun x=>(mode_hasDerivAt j x).continuousAt
  apply simple_read m
  · exact fun j=>(hm j).comp (continuous_snd.comp continuous_snd)
  · intro z
    apply simple_read p
    · exact fun j=>(hm j).comp continuous_fst
    · intro u
      apply simple_read q
      · exact fun j=>(hm j).comp (continuous_fst.comp continuous_snd)
      · exact fun v=>continuous_const

theorem midpoint (p q m:ℕ) (F:ℝ→ℝ→ℝ→E):
    Continuous (fun x:ℝ×ℝ=>interpolateCubeSlopeZ p q m F x.1 x.2 (1/2)):=by
  simp only [interpolateCubeSlopeZ,interpolateUV,interpolateSlope,interpolate]
  have hm(j:ℕ):Continuous (mode j):=continuous_iff_continuousAt.2 fun x=>(mode_hasDerivAt j x).continuousAt
  apply simple_read m
  · exact fun _=>continuous_const
  · intro z
    apply simple_read p
    · exact fun j=>(hm j).comp continuous_fst
    · intro u
      apply simple_read q
      · exact fun j=>(hm j).comp continuous_snd
      · exact fun v=>continuous_const
end
end ColdStartV13.VisitGaussianDCTContinuity
#print axioms ColdStartV13.VisitGaussianDCTContinuity.midpoint

open Set Finset MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianNativeTensorRows
namespace ColdStartV13.VisitGaussianAnalyticStencil
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Quantitative assembly of the original unperturbed W/G stencils.
The W comparison is against the genuine continuous signed-clock row;
the G comparison is against its genuine vertical counterpart. -/
theorem price (μ:Measure Ω) [SFinite μ] (p:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (Dθ:ℝ→ℝ→Ω→E)
    {R L r δ BV BS:ℝ} (hL:0≤L) (hr:0≤r) (hδ:0≤δ) (hψ:0<R^2/L) (hBV:0≤BV) (hBS:0≤BS)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L):
    let m:ℕ:=2^p
    let Q:=fun u v z noise=>interpolateCube (m^2) m m (fun t x y=>F t x y noise) u v z
    let Qθ:=fun u v noise=>interpolateCubeSlopeZ (m^2) m m (fun t x y=>F t x y noise) u v (1/2)
    let Δ:=fun u v z noise=>Q u v z noise-F u v z noise
    let Δθ:=fun u v noise=>Qθ u v noise-Dθ u v noise
    (∀u∈unit,∀v∈unit,∀z∈unit,MemLp (Δ u v z) 2 μ ∧ VisitRMS.rms μ (Δ u v z)≤BV) →
    (∀u∈unit,∀v∈unit,MemLp (Δθ u v) 2 μ ∧ VisitRMS.rms μ (Δθ u v)≤BS) →
    (∀u∈unit,∀v∈unit,∀z∈unit,Measurable (Δ u v z)) →
    (∀u∈unit,∀v∈unit,Measurable (Δθ u v)) →
    (∀noise,∀u∈unit,∀z∈unit,ContinuousOn (fun v=>Δ u v z noise) unit) →
    (∀noise,∀v∈unit,∀z∈unit,ContinuousOn (fun u=>Δ u v z noise) unit) →
    (∀noise,∀u∈unit,∀v∈unit,ContinuousOn (fun z=>Δ u v z noise) unit) →
    (∀noise,ContinuousOn (fun p:ℝ×ℝ=>Δθ p.1 p.2 noise) (unit ×ˢ unit)) →
    ∀u∈unit,∀v∈unit,∀z∈unit,
      let T:=fun (j:Cube p) noise=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2) noise
      let D:=fun t k b noise=>∫ x in (0:ℝ)..k,gradeWeight p R x • F t x b noise
      let S:=fun noise=>∫t in (0:ℝ)..u,∫x in (0:ℝ)..1,gradeWeight p R x • Dθ t x noise
      let G:=fun noise=>∫t in (0:ℝ)..u,F t 0 (1/2) noise-F t 1 (1/2) noise
      let Z:=fun b noise=>∫t in (0:ℝ)..b,F u 0 t noise
      let Werr:=fun noise=>(∑j,thetaW p r δ R L u v z j • T j noise)-
        (r • (D u 1 (1/2) noise-D 0 1 (1/2) noise-D u v z noise)-(δ/(R^2/L)) • S noise)
      let Gerr:=fun noise=>(∑j,thetaG p r δ R L u z j • T j noise)-
        (δ • G noise+(r*(R^2/L)) • (Z z noise-Z (1/2) noise))
      (MemLp Werr 2 μ ∧ VisitRMS.rms μ Werr≤(3*r)*(L*BV)+(δ/(R^2/L))*(L*BS)) ∧
        (MemLp Gerr 2 μ ∧ VisitRMS.rms μ Gerr≤δ*(2*BV)+(2*r*(R^2/L))*BV):=by
  intro m Q Qθ Δ Δθ hVal hSlope hmV hmS hvC huC hzC hSC u hu v hv z hz T D S G Z Werr Gerr
  let ΔD:=fun t k b noise=>∫ x in (0:ℝ)..k,gradeWeight p R x • Δ t x b noise
  let ΔS:=fun noise=>∫ t in (0:ℝ)..u,∫ x in (0:ℝ)..1,gradeWeight p R x • Δθ t x noise
  let ΔG:=fun noise=>∫t in (0:ℝ)..u,Δ t 0 (1/2) noise-Δ t 1 (1/2) noise
  let ΔZ:=fun b noise=>∫t in (0:ℝ)..b,Δ u 0 t noise
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have h1:(1:ℝ)∈unit:=by norm_num [unit]
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hD(t k b:ℝ)(ht:t∈unit)(hk:k∈unit)(hb:b∈unit):MemLp (ΔD t k b) 2 μ ∧ VisitRMS.rms μ (ΔD t k b)≤L*BV:=
    VisitGaussianStencilError.horizontal μ p R L hL hα Δ BV hBV hVal
      (fun t ht b hb noise=>hvC noise t ht b hb) hmV t k b ht hk hb
  have hS:MemLp ΔS 2 μ ∧ VisitRMS.rms μ ΔS≤L*BS:=
    VisitGaussianDoubleError.weighted μ Δθ (gradeWeight p R) hL hBS (grade_cont p R).continuousOn
      (fun t ht=>grade_bound hα ht) hSC hmS hSlope u hu
  have hG:MemLp ΔG 2 μ ∧ VisitRMS.rms μ ΔG≤2*BV:=by
    let V:=fun t noise=>Δ t 0 (1/2) noise-Δ t 1 (1/2) noise
    have hM(t)(ht:t∈unit):MemLp (V t) 2 μ ∧ VisitRMS.rms μ (V t)≤2*BV:=by
      have l:=hVal t ht 0 h0 (1/2) hmid
      have r:=hVal t ht 1 h1 (1/2) hmid
      exact ⟨l.1.sub r.1,(VisitRMS.rms_sub_le μ l.1 r.1).trans ((add_le_add l.2 r.2).trans_eq (by ring))⟩
    have h:=VisitGaussianIntegratedError.weighted μ V (fun _=>1) 1 (2*BV) (by positivity) zero_le_one continuousOn_const
       (fun _ _=>by norm_num) hM
       (fun noise=>(huC noise 0 h0 _ hmid).sub (huC noise 1 h1 _ hmid))
       (fun t ht=>(hmV t ht 0 h0 _ hmid).sub (hmV t ht 1 h1 _ hmid)) u hu
    have hh:VisitRMS.rms μ ΔG≤u*(2*BV):=by simpa only [ΔG,V,one_smul,one_mul] using h.2
    exact ⟨by simpa only [ΔG,V,one_smul] using h.1,hh.trans (mul_le_of_le_one_left (mul_nonneg (by norm_num) hBV) hu.2)⟩
  have hZ(b)(hb:b∈unit):MemLp (ΔZ b) 2 μ ∧ VisitRMS.rms μ (ΔZ b)≤BV:=by
    let V:=fun t=>Δ u 0 t
    have h:=VisitGaussianIntegratedError.weighted μ V (fun _=>1) 1 BV hBV zero_le_one continuousOn_const
      (fun _ _=>by norm_num) (fun t ht=>hVal u hu 0 h0 t ht)
      (fun noise=>hzC noise u hu 0 h0) (fun t ht=>hmV u hu 0 h0 t ht) b hb
    have hh:VisitRMS.rms μ (ΔZ b)≤b*BV:=by simpa only [ΔZ,V,one_smul,one_mul] using h.2
    exact ⟨by simpa only [ΔZ,V,one_smul] using h.1,hh.trans (mul_le_of_le_one_left hBV hb.2)⟩

  -- The sampled polynomial is continuous regardless of its values.
  have Qc(noise:Ω):Continuous (fun p:ℝ×ℝ×ℝ=>Q p.1 p.2.1 p.2.2 noise):=
    VisitGaussianDCTContinuity.value (m^2) m m (fun t x y=>F t x y noise)
  have Qsc(noise:Ω):Continuous (fun p:ℝ×ℝ=>Qθ p.1 p.2 noise):=
    VisitGaussianDCTContinuity.midpoint (m^2) m m (fun t x y=>F t x y noise)
  have eqD(t k b:ℝ)(ht:t∈unit)(hk:k∈unit)(hb:b∈unit)(noise:Ω):
      ΔD t k b noise=(∫x in (0:ℝ)..k,gradeWeight p R x • Q t x b noise)-D t k b noise:=by
    let map:=fun x:ℝ=>(t,x,b)
    have hm:Continuous map:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hQ:Continuous (fun x=>Q t x b noise):=(Qc noise).comp hm
    have hF:ContinuousOn (fun x=>F t x b noise) unit:=by
      have e:(fun x=>F t x b noise)=(fun x=>Q t x b noise-Δ t x b noise):=funext fun x=>by dsimp only [Δ];abel
      rw [e];exact hQ.continuousOn.sub (hvC noise t ht b hb)
    have hQI:IntervalIntegrable (fun x=>gradeWeight p R x • Q t x b noise) volume 0 k:=
      ((grade_cont p R).smul hQ).intervalIntegrable _ _
    have hFI:IntervalIntegrable (fun x=>gradeWeight p R x • F t x b noise) volume 0 k:=
      (((grade_cont p R).continuousOn.smul hF).mono (Icc_subset_Icc_right hk.2)).intervalIntegrable_of_Icc hk.1
    change (∫x in (0:ℝ)..k,gradeWeight p R x • (Q t x b noise-F t x b noise))=_
    simp only [smul_sub]
    exact intervalIntegral.integral_sub hQI hFI
  have eqS(noise:Ω):ΔS noise=
      (∫t in (0:ℝ)..u,∫x in (0:ℝ)..1,gradeWeight p R x • Qθ t x noise)-S noise:=by
    let FQ:=fun t x=>gradeWeight p R x • Qθ t x noise
    let FD:=fun t x=>gradeWeight p R x • Dθ t x noise
    have hQ:ContinuousOn (Function.uncurry FQ) (unit ×ˢ unit):=
      (((grade_cont p R).comp continuous_snd).smul (Qsc noise)).continuousOn
    have hD:ContinuousOn (Function.uncurry FD) (unit ×ˢ unit):=by
      have heq:Function.uncurry FD=(fun q:ℝ×ℝ=>gradeWeight p R q.2 • (Qθ q.1 q.2 noise-Δθ q.1 q.2 noise)):=by
        funext q;change gradeWeight p R q.2 • Dθ q.1 q.2 noise=gradeWeight p R q.2 • (Qθ q.1 q.2 noise-Δθ q.1 q.2 noise)
        congr 1;dsimp only [Δθ];abel
      rw [heq]
      exact ((grade_cont p R).comp continuous_snd).continuousOn.smul ((Qsc noise).continuousOn.sub (hSC noise))
    have h(t)(ht:t∈unit):
        (∫x in (0:ℝ)..1,gradeWeight p R x • Δθ t x noise)=
        (∫x in (0:ℝ)..1,FQ t x)-(∫x in (0:ℝ)..1,FD t x):=by
      have e:(fun x=>gradeWeight p R x • Δθ t x noise)=(fun x=>FQ t x-FD t x):=by
        funext x;dsimp only [Δθ,FQ,FD];rw [smul_sub]
      have hcomp(H:ℝ→ℝ→E)(hH:ContinuousOn (Function.uncurry H) (unit ×ˢ unit)):
          IntervalIntegrable (H t) volume 0 1:=by
        let map:=fun x:ℝ=>(t,x)
        have hm:Continuous map:=continuous_const.prodMk continuous_id
        exact (hH.comp hm.continuousOn (fun x hx=>⟨ht,hx⟩)).intervalIntegrable_of_Icc zero_le_one
      rw [e,intervalIntegral.integral_sub (hcomp FQ hQ) (hcomp FD hD)]
    have Eq:ΔS noise=(∫t in (0:ℝ)..u,(∫x in (0:ℝ)..1,FQ t x)-(∫x in (0:ℝ)..1,FD t x)):=by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hu.1] at ht
      exact h t (Icc_subset_Icc_right hu.2 ht)
    have hIc(H:ℝ→ℝ→E)(hH:ContinuousOn (Function.uncurry H) (unit ×ˢ unit)):
        IntervalIntegrable (fun t=>∫x in (0:ℝ)..1,H t x) volume 0 u:=
      ((VisitGaussianDoubleError.integral_cont hH).mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
    rw [Eq,intervalIntegral.integral_sub (hIc FQ hQ) (hIc FD hD)]
  have eqG(noise:Ω):ΔG noise=
      (∫t in (0:ℝ)..u,Q t 0 (1/2) noise-Q t 1 (1/2) noise)-G noise:=by
    have hc(b:ℝ):Continuous (fun t=>Q t b (1/2) noise):=(Qc noise).comp
      (show Continuous (fun t:ℝ=>(t,b,(1/2:ℝ))) from continuous_id.prodMk continuous_const)
    have hr(b:ℝ)(hb:b∈unit):ContinuousOn (fun t=>F t b (1/2) noise) unit:=by
      have e:(fun t=>F t b (1/2) noise)=(fun t=>Q t b (1/2) noise-Δ t b (1/2) noise):=funext fun t=>by dsimp only [Δ];abel
      rw [e];exact (hc b).continuousOn.sub (huC noise b hb (1/2) hmid)
    have QI:IntervalIntegrable (fun t=>Q t 0 (1/2) noise-Q t 1 (1/2) noise) volume 0 u:=((hc 0).sub (hc 1)).intervalIntegrable _ _
    have FI:IntervalIntegrable (fun t=>F t 0 (1/2) noise-F t 1 (1/2) noise) volume 0 u:=
      (((hr 0 h0).sub (hr 1 h1)).mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
    have e:ΔG noise=(∫t in (0:ℝ)..u,(Q t 0 (1/2) noise-Q t 1 (1/2) noise)-(F t 0 (1/2) noise-F t 1 (1/2) noise)):=by
      apply intervalIntegral.integral_congr;intro t ht;dsimp only [Δ];abel
    rw [e,intervalIntegral.integral_sub QI FI]
  have eqZ(b:ℝ)(hb:b∈unit)(noise:Ω):ΔZ b noise=
      (∫t in (0:ℝ)..b,Q u 0 t noise)-Z b noise:=by
    have hc:Continuous (fun t=>Q u 0 t noise):=(Qc noise).comp
      (show Continuous (fun t:ℝ=>(u,(0:ℝ),t)) from continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hF:ContinuousOn (fun t=>F u 0 t noise) unit:=by
      have e:(fun t=>F u 0 t noise)=(fun t=>Q u 0 t noise-Δ u 0 t noise):=funext fun t=>by dsimp only [Δ];abel
      rw [e];exact hc.continuousOn.sub (hzC noise u hu 0 h0)
    exact intervalIntegral.integral_sub (hc.intervalIntegrable _ _) ((hF.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1)
  have eW:Werr=r • (ΔD u 1 (1/2)-ΔD 0 1 (1/2)-ΔD u v z)-(δ/(R^2/L)) • ΔS:=by
    funext noise
    have decomp:(∑j,thetaW p r δ R L u v z j • T j noise)=
        r • ((∑j,dRow p R u 1 (1/2) j • T j noise)-(∑j,dRow p R 0 1 (1/2) j • T j noise)-
          (∑j,dRow p R u v z j • T j noise))-(δ/(R^2/L)) • (∑j,zdRow p R u j • T j noise):=by
      simp only [thetaW,Pi.sub_apply,Pi.smul_apply,sub_smul,smul_sub,smul_smul,Finset.sum_sub_distrib,Finset.smul_sum,smul_eq_mul]
    rw [show Werr noise=(∑j,thetaW p r δ R L u v z j • T j noise)-_ from rfl,decomp]
    rw [horizontal p (fun t x b=>F t x b noise), horizontal p (fun t x b=>F t x b noise),
        horizontal p (fun t x b=>F t x b noise),midpoint_slope p (fun t x b=>F t x b noise)]
    change (r • ((∫x in (0:ℝ)..1,gradeWeight p R x • Q u x (1/2) noise)-
        (∫x in (0:ℝ)..1,gradeWeight p R x • Q 0 x (1/2) noise)-
        (∫x in (0:ℝ)..v,gradeWeight p R x • Q u x z noise))-
        (δ/(R^2/L)) • (∫t in (0:ℝ)..u,∫x in (0:ℝ)..1,gradeWeight p R x • Qθ t x noise))-
      (r • (D u 1 (1/2) noise-D 0 1 (1/2) noise-D u v z noise)-(δ/(R^2/L)) • S noise)=
        r • (ΔD u 1 (1/2) noise-ΔD 0 1 (1/2) noise-ΔD u v z noise)-(δ/(R^2/L)) • ΔS noise
    rw [eqD u 1 (1/2) hu h1 hmid noise,eqD 0 1 (1/2) h0 h1 hmid noise,eqD u v z hu hv hz noise,eqS noise]
    simp only [smul_sub]
    abel
  have eG:Gerr=δ • ΔG+(r*(R^2/L)) • (ΔZ z-ΔZ (1/2)):=by
    funext noise
    have decomp:(∑j,thetaG p r δ R L u z j • T j noise)=
        δ • (∑j,gRow p u j • T j noise)+(r*(R^2/L)) • (∑j,zRow p u z j • T j noise):=by
      simp only [thetaG,Pi.add_apply,Pi.smul_apply,add_smul,smul_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_eq_mul]
    rw [show Gerr noise=(∑j,thetaG p r δ R L u z j • T j noise)-_ from rfl,decomp]
    rw [spare p (fun t x b=>F t x b noise),vertical p (fun t x b=>F t x b noise)]
    have ec(y:ℝ):IntervalIntegrable (fun t=>Q t y (1/2) noise) volume 0 u:=
      ((Qc noise).comp (show Continuous (fun t:ℝ=>(t,y,(1/2:ℝ))) from continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    change (δ • ((∫t in (0:ℝ)..u,Q t 0 (1/2) noise)-(∫t in (0:ℝ)..u,Q t 1 (1/2) noise))+

        (r*(R^2/L)) • ((∫x in (0:ℝ)..z,Q u 0 x noise)-(∫x in (0:ℝ)..(1/2),Q u 0 x noise)))-
      (δ • G noise+(r*(R^2/L)) • (Z z noise-Z (1/2) noise))=
        δ • ΔG noise+(r*(R^2/L)) • (ΔZ z noise-ΔZ (1/2) noise)
    rw [←intervalIntegral.integral_sub (ec 0) (ec 1),eqG noise,eqZ z hz noise,eqZ (1/2) hmid noise]
    simp only [smul_sub]
    abel
  rw [eW,eG]
  exact VisitGaussianStencilError.after_cancel μ hr hδ hψ _ _ _ _ _ _ _
     (hD u 1 (1/2) hu h1 hmid) (hD 0 1 (1/2) h0 h1 hmid) (hD u v z hu hv hz) hS hG (hZ z hz) (hZ (1/2) hmid)
end
end ColdStartV13.VisitGaussianAnalyticStencil
#print axioms ColdStartV13.VisitGaussianAnalyticStencil.price

