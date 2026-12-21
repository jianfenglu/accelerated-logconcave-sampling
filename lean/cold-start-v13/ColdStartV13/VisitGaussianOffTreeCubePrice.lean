import ColdStartV13.VisitGaussianOffTreeFitScale
import ColdStartV13.VisitGaussianReadCoordinatesCut
import ColdStartV13.VisitGaussianFitCubeSupport
import ColdStartV13.VisitGaussianActualAngleSlice
import ColdStartV13.VisitGaussianActualHorizontalSlice
import ColdStartV13.VisitGaussianHorizontalEnvelope
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianPureClockUSlope
import ColdStartV13.VisitCoefficientScheduledRawDerivative
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainSkewScalar
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficients ColdStartV13.Precision ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientDerivativeFixture
open ColdStartV13.VisitCoefficientScheduledRawDerivative
open ColdStartV13.VisitGaussianJointStencilChart ColdStartV13.VisitGaussianOrderedCubeTable
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitGaussianLiteralAngularMoment
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13OrderedGainGeometry ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.VisitGaussianOffTreeCubePrice
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The same actual pure-axis / DCT rate proof as the physical-tree
cube, but evaluated on the arbitrary original reference radius and speed.
The input orbit solves the actual ODE and is Gaussian-preserving; no
numeric moment premise. -/
theorem actual (C:Data d) (B:ℕ) (hA₀:8040≤C.A) (hAB:2*(2*(B+8)+3)+1≤C.A)
    {r R δ:ℝ} (hrK:C.q^C.k≤r) (hr1:r≤1) (hδ:1/2≤δ) (hτ:r*δ≤(C.q^16)⁻¹)
    (hRq:C.q^2≤R) (hR1:R≤1/2)
    (A:ℝ→ℝ→E→E→E) (φ:E≃E) (Ψ:ℝ→Z→Z) (x:E)
    (hA₀':∀θ y w,A 0 θ y w=w):
    let s:=endpoint R
    let b:=(s+1)/2
    let f:=force C
    (∀v∈Ioo (-b) b,∀θ,|θ|≤(1-s)/16→∀y w,HasDerivAt (fun u=>A u θ y w)
      ((-r) • f (r*Real.sqrt (1-v^2-θ^2)) (y+(r*v) • A v θ y w)) v) →
    (ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ univ)) →
    (∀w,φ w=A s 0 x w) → (∀z,Ψ 0 z=z) →
    (∀t∈unit,MeasurePreserving (Ψ t) Γ Γ) →
    (∀t∈unit,∀z,HasDerivAt (fun u=>Ψ u z)
      (VisitCoefficientLightOrbitUnique.vector C.U C.a r s x δ (fun y v=>A v 0 y.1 y.2) φ (Ψ t z)) t) →
    let F:=fun t v c z=>row A f C.p r R C.L x (v,c,Ψ t z)
    let Dθ:=fun t v z=>tiltSlope A f C.p r R C.L x (v,1/2,Ψ t z)
    let Dt:=fun t v z=>derivWithin (fun u=>F u v (1/2) z) unit t
    let budget:=(((2:ℝ)^C.L)⁻¹)^(B+8)
    (∀u∈unit,∀v∈unit,∀c∈unit,
      let D:=VisitCoefficientRawRatePieces.Qval C.p F u v c-F u v c
      MemLp D 2 Γ ∧ VisitRMS.rms Γ D≤budget) ∧
    (∀u∈unit,∀v∈unit,
      let D:=VisitCoefficientRawRatePieces.Qtilt C.p F u v-Dθ u v
      MemLp D 2 Γ ∧ VisitRMS.rms Γ D≤budget) ∧
    ∀u∈unit,∀v∈unit,
      let D:=VisitCoefficientRawRatePieces.Qclock C.p F u v-Dt u v
      MemLp D 2 Γ ∧ VisitRMS.rms Γ D≤budget:=by
  intro s b f hODE hA hΦ hφ0 hnoise hΨ F Dθ Dt budget
  have moment:OriginalMoment (Fin d):=VisitGaussianActualOriginalMoment.actual (Fin d)
  let p:=C.p
  let L:=C.L
  let m:ℕ:=2^p
  let k:=L-5
  let q:=C.q
  let J:=G L^(82*L)
  let N:=2*L-1
  let Λ:ℝ:=2^20*((L:ℝ)+1)^3
  let T:=fun v=>time p R v
  let θ:=fun c=>tilt R L c
  have h90:90≤C.A:=by omega
  obtain ⟨_,hq,hq1,_,_,_,_⟩:=ColdStartV13.ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut
  obtain ⟨hr,hR,_,hDim,_,_,_,_,hGradeR,hα,_,_⟩:=
    VisitGaussianOffTreeFitScale.budget C hrK hr1 hδ hτ hRq hR1
  have hL:34≤L:=by
    change 34≤C.k^2*C.p
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left C.k16 2) C.p1
    omega
  have hL32:32≤L:=by omega
  have hLK:L≤C.k^3:=bits_le C.k16 rfl C.cut
  have hM:m=C.k^C.A:=(M₀_dyadic (show C.k=2^C.s from rfl)).symm
  have hSchedule:=VisitGaussianScheduleCut.actual (by have:=C.k16;omega:2≤C.k)
    (by omega:4≤C.A) hL hLK hM
  have hMax:2*L≤m:=hSchedule.2.2.2.2.1
  have hm:2≤m:=by omega
  have hα':alpha p R≤1/2:=by
    have h1:(m:ℝ)>0:=by positivity
    have h2:2*(L:ℝ)≤m:=by exact_mod_cast hMax
    have hh:(m:ℝ)*alpha p R≤(L:ℝ):=hα
    apply (le_div_iff₀ (by norm_num:0<(2:ℝ))).2
    have H:0≤(m:ℝ)*(1-2*alpha p R):=by nlinarith only [h2,hh]
    have H':0≤1-2*alpha p R:=nonneg_of_mul_nonneg_left (by simpa only [mul_comm] using H) h1
    linarith only [H']
  obtain ⟨hs,hs1,hss,he,hGeo⟩:=VisitGaussianPhysicalCubeGeometry.actual p L hR hR1 hL32
  have hsb:s<b:=by dsimp only [b];linarith only [hs1]
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have hT(v:ℝ)(hv:v∈unit):T v∈Icc (0:ℝ) s:=time_bounds p R hv.1 hv.2
  have hTube(c:ℝ)(hc:c∈unit):θ c∈Ioo (-b) b ∧ |θ c|≤(1-s)/16:=
    ⟨(hGeo 0 h0 c hc).2.2.1,(hGeo 0 h0 c hc).2.2.2.1⟩
  have hρ:Real.sqrt (1-s^2)=R:=by rw [hss,show 1-(1-R^2)=R^2 by ring,Real.sqrt_sq hR.le]
  have ha:C.a≤q^5:=pow_le_pow_of_le_one hq.le (hq1.trans (by norm_num)) (by omega)
  have ha32:C.a≤(1/2:ℝ)^5:=ha.trans (pow_le_pow_left₀ hq.le hq1 5)
  have hsm:C.a*3≤1/8:=by norm_num at ha32 ⊢;linarith
  have hSmall:C.a*(r*s)^2≤1/8:=by
    have hsR:r*s≤1:=((mul_le_of_le_one_right hr.le hs1.le).trans hr1)
    exact ((mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ (mul_nonneg hr.le hs.le) hsR)).trans ha32).trans (by norm_num)
  have hGrade:|δ| * C.a*r≤(Real.sqrt (1-s^2)/2)^2:=by
    rw [hρ];exact hGradeR
  let S:=fun (z:Z) t=>A t 0 z.1 z.2
  have hS:VisitCoefficientLightOrbitUnique.ode C.U C.a r s S:=by
    intro y
    refine ⟨hA₀' 0 y.1 y.2,?_⟩
    intro t ht
    have ht':t∈Ioo (-b) b:=⟨(neg_lt_zero.mpr (hs.trans hsb)).trans_le ht.1,ht.2.trans_lt hsb⟩
    have H:=hODE t ht' 0 (by simpa only [abs_zero] using he.le) y.1 y.2
    change HasDerivWithinAt (fun u=>A u 0 y.1 y.2)
      (-r • f (r*Real.sqrt (1-t^2)) (y.1+(r*t) • A t 0 y.1 y.2)) (Icc 0 s) t
    simpa only [zero_pow (by decide:2≠0),sub_zero] using H.hasDerivWithinAt (s:=Icc 0 s)
  have hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    contDiffOn_infty.2 (fun n=>ColdStartV13.GainActualForwardClock.actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode n)
  have hJ:0≤J:=pow_nonneg (zero_le_one.trans (G_floor L).2.1) _
  have hmFreq:2*(k+4)≤m:=hSchedule.2.2.2.2.2.1
  have hKfreq:2*(k+4)+1≤N:=hSchedule.2.2.1.le
  have hLN:N≤2*L:=hSchedule.2.2.2.1
  have hnL:k+5≤L:=hSchedule.2.1.le
  have hAt(c)(hc:c∈unit)(v)(hv:v∈Ioo (-b) b)(θ') (hθ:θ'=0 ∨ θ'=θ c)(y w:E):
      HasDerivAt (fun u=>A u θ' y w) ((-r) • f (r*Real.sqrt (1-v^2-θ'^2)) (y+(r*v) • A v θ' y w)) v:=by
    have he':|θ'| ≤ ((1-s)/16):=by
      rcases hθ with h|h
      · rw [h,abs_zero];exact he.le
      · rw [h];exact (hTube c hc).2
    exact hODE v hv θ' he' y w
  have hJabs:(22000/((m-1:ℕ):ℝ)^(k-6))*Real.sqrt ((Fintype.card (Fin d):ℝ)*J)≤budget:=by
    simpa only [Fintype.card_fin] using VisitGaussianLocalNumeric.absorption C.k16 hL hLK hA₀ hAB hM hDim
  have hΛR:0≤Real.sqrt (1-s^2)/2:=by positivity
  have hΛR1:Real.sqrt (1-s^2)/2≤1:=by rw [hρ];linarith only [hR1]
  obtain ⟨hΛ,hΛN,hΛK,hΛB,hlΛ,hCl₁,hCl₂⟩:=
    VisitGaussianLocalNumeric.clock_ceiling (L:=L) (by omega) hΛR hΛR1 C.pars.1.le C.pars.2.1 hr.le hr1
  let P:ℝ:=(Real.sqrt (1-s^2)/2*C.a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
  have hJclock:2*VisitGaussianClockInterpolate.Kprice Λ 192 P (k+3)+
      VisitGaussianClockInterpolate.Kprice Λ 192 P (k+4)≤J:=by
    have h:=VisitGaussianLocalNumeric.clock (L:=L) hnL (zero_le_one.trans hΛ) hCl₁ hlΛ hCl₂
    exact h.trans (pow_le_pow_right₀ (G_floor L).2.1 (by omega))
  have hGridTime(u v c:ℝ)(hu:u∈unit)(hv:v∈unit)(hc:c∈unit)(i:Fin d):
      let D:=fun z=>F u v c z i-interpolate (m^2) (fun t=>F t v c z i) u
      MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((1+valueNorm (m^2))*(2/((m-1:ℕ):ℝ)^(k+1)))^2*J:=by
    obtain ⟨ht,htb,hθb,_,hθa,hd,_,_,hwidth⟩:=hGeo v hv c hc
    obtain ⟨Y,Q,hY,hQ⟩:=solve C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode hd
    have h:=VisitGaussianSameOrbitClockSlice.actual C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
      hs hs1 hSmall x N δ C.pars.2.1 hGrade hsm hd Y Q hY hQ ht.1 htb.2 hθa
      A hA₀' (hAt c hc) φ Ψ hS hΦ hφ0 hΨ i L k (m^2) m (by positivity)
      (by have hh:=Nat.le_self_pow (by decide:2≠0) m;omega) hmFreq Λ hΛ hΛN hKfreq hLN hΛK hΛB hwidth u hu
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hJclock (sq_nonneg _))⟩

  have hΔθ(u v c:ℝ)(hv:v∈unit)(hc:c∈unit)(z:Z)(i:Fin d):
      derivWithin (fun a=>F u v a z i) unit c=
        tiltSlope A f p r R L x (v,c,Ψ u z) i:=by
    obtain ⟨_,hvb,htz,_,_,hd,_,_,_⟩:=hGeo v hv c hc
    have hdom:(v,c,Ψ u z)∈domain p R L b:=
      ⟨hvb,htz,by linarith only [hd]⟩
    exact VisitGaussianReadCoordinates.tilt_on_tape A f p hr x (hf.of_le (by simp)) hA v c hc (Ψ u z) hdom i
  have hTilt(u v c:ℝ)(hu:u∈unit)(hv:v∈unit)(hc:c∈unit)(i:Fin d):
      let D:=fun z=>F u v c z i-interpolate m (fun a=>F u v a z i) c
      let P:=fun z=>derivWithin (fun a=>F u v a z i) unit c-interpolateSlope m (fun a=>F u v a z i) c
      let CV:=(1+valueNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
      let CS:=(2+slopeNorm m)*(2/((m-1:ℕ):ℝ)^(k+1))
      (MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤CV^2*J) ∧
      (MemLp P 2 Γ ∧ (∫z,(P z)^2 ∂Γ)≤CS^2*J):=by
    intro D P CV CS
    have ht:=hT v hv
    have htb:(T v)<b:=ht.2.trans_lt hsb
    have hTube'(c:ℝ)(hc:c∈unit):|θ c| < b:=abs_lt.2 (hTube c hc).1
    have HB:=VisitGaussianActualAngleSlice.actual moment C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode
      hR hR1 ht.1 ht.2 htb L k m (by omega) hnL (by omega) hmFreq A hA₀' hTube' hAt
      x (Ψ u) (hnoise u hu) i c hc
    have hJ':3*((Fintype.card (Fin d):ℝ)*(G L)^(66*L))≤J:=by
      simpa only [Fintype.card_fin,VisitGaussianLocalNumeric.G,J] using
        (VisitGaussianLocalNumeric.common (L:=L) (n:=L) (by omega) hDim le_rfl).1
    exact ⟨⟨HB.1.1,HB.1.2.trans (mul_le_mul_of_nonneg_left hJ' (sq_nonneg _))⟩,
      ⟨HB.2.1,HB.2.2.trans (mul_le_mul_of_nonneg_left hJ' (sq_nonneg _))⟩⟩
  have hHorizontal(u v c:ℝ)(hu:u∈unit)(hv:v∈unit)(hc:c∈unit)(i:Fin d):
      let D:=fun z=>F u v c z i-interpolate m (fun a=>F u a c z i) v
      MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((1+valueNorm m)*(2/((m-1:ℕ):ℝ)^(k+1)))^2*J:=by
    intro Eerr
    have hθb:θ c∈Ioo (-b) b:=(hTube c hc).1
    let y:=fun g=>GainAngleRead.shiftedCenter A r x g (θ c)
    have hy:Continuous y:=by
      let M:=fun g:E=>(θ c,(0:ℝ),x,g)
      have hM:Continuous M:=by dsimp [M];fun_prop
      have h:=continuousOn_univ.1 (hA.continuousOn.comp hM.continuousOn (fun z _=>⟨hθb,mem_univ _⟩))
      have hAf:Continuous (fun g:E=>A (θ c) 0 x g):=h
      change Continuous (fun g:E=>x+(r*θ c) • A (θ c) 0 x g)
      exact (continuous_const:Continuous (fun _:E=>x)).add
        ((continuous_const:Continuous (fun _:E=>r*θ c)).smul hAf)
    have hT'(v:ℝ)(hv:v∈unit):T v∈Ioo (-b) b:=(hGeo v hv c hc).2.1
    have hD(v:ℝ)(hv:v∈unit):0<1-(T v)^2-(θ c)^2:=by have h:=(hGeo v hv c hc).2.2.2.2.2.1;linarith
    have hAd(v)(hv:v∈unit)(y w:E):HasDerivAt (fun t=>A t (θ c) y w)
      ((-r) • f (r*Real.sqrt (1-(T v)^2-(θ c)^2)) (y+(r*T v) • A (T v) (θ c) y w)) (T v):=
      hAt c hc (T v) (hT' v hv) (θ c) (Or.inr rfl) y w
    let Jv:=fun n v z=>VisitGaussianGradedMaterialJet.jet f p r R (θ c) n
      (v,y (Ψ u z).2,A (T v) (θ c) (y (Ψ u z).2) (Ψ u z).1) i
    obtain ⟨hCv,hDv,hMv,hZero,hEq⟩:=
      VisitGaussianHorizontalEnvelope.profiles A f p hr hf hA hAd hD hθb hT' x (Ψ u) (hnoise u hu).measurable i
    have hCost(n)(hn:0<n)(hNL:n≤L)(t)(ht:t∈unit):
        MemLp (Jv n t) 2 Γ ∧ (∫z,(Jv n t z)^2 ∂Γ)≤J/3:=by
      obtain ⟨_,_,_,_,_,_,hθs,hbd,_⟩:=hGeo t ht c hc
      have hAp(a)(ha:a∈Icc (0:ℝ) s)(y w:E):HasDerivAt (fun t=>A t (θ c) y w)
          ((-r) • f (r*Real.sqrt (1-a^2-(θ c)^2)) (y+(r*a) • A a (θ c) y w)) a:=
        hAt c hc a ⟨(neg_lt_zero.mpr (hs.trans hsb)).trans_le ha.1,ha.2.trans_lt hsb⟩
          (θ c) (Or.inr rfl) y w
      have HH:=VisitGaussianActualHorizontalSlice.order moment C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode p L n
        hn hNL (hNL.trans (by omega)) t ht i hα hα' hs hs1.le hθs hbd hT A hA₀' hAp x hy.measurable (Ψ u) (hnoise u hu)
      have hh:=VisitGaussianLocalNumeric.common (L:=L) (n:=n) (by omega) hDim hNL
      have e:(fun z=>iteratedDerivWithin n (fun a=>F u a c z i) unit t)=Jv n t:=funext (hEq n t ht)
      change MemLp (fun z:Z=>iteratedDerivWithin n (fun a=>F u a c z i) unit t) 2 Γ ∧
        (∫z:Z,(iteratedDerivWithin n (fun a=>F u a c z i) unit t)^2 ∂Γ)≤_ at HH
      have e₂:(fun z:Z=>(iteratedDerivWithin n (fun a=>F u a c z i) unit t)^2)=
          fun z=>((Jv n t z)^2):=
        funext (fun z=>congrArg (fun w:ℝ=>w^2) (congrFun e z))
      rw [e,e₂] at HH
      have hcap:((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*((n:ℝ)*
          ((Fintype.card (Fin d):ℝ)*G L^(66*L)))≤J/3:=by
        apply (le_div_iff₀ (show (0:ℝ)<3 by norm_num)).2
        rw [mul_comm _ (3:ℝ)]
        simpa only [Fintype.card_fin,J] using hh.2
      exact ⟨HH.1,HH.2.trans hcap⟩
    have h:=VisitGaussianMeasurableSlices.prices Γ Jv k m m (by omega) (by omega) hmFreq hCv hDv hMv (J/3) (J/3)
      (fun t ht=>hCost (k+4) (by omega) (by omega) t ht)
      (fun t ht=>hCost (k+5) (by omega) hnL t ht) v hv
    have ea:Eerr=(fun z=>Jv 0 v z-interpolate m (fun a=>Jv 0 a z) v):=by
      funext z
      have ez:(fun a:ℝ=>F u a c z i)=(fun a=>Jv 0 a z):=
        funext (fun a=>congrFun (hZero a).symm z)
      dsimp only [Eerr]
      rw [ez]
      exact congrArg (fun w:ℝ=>w-interpolate m (fun a=>Jv 0 a z) v) (congrFun ez v)
    rw [ea]
    exact ⟨h.1.1,h.1.2.trans_eq (by ring)⟩
  have hGridClockSlope(u v:ℝ)(hu:u∈unit)(hv:v∈unit)(i:Fin d):
      let D:=fun z=>Dt u v z i-interpolateSlope (m^2) (fun t=>F t v (1/2) z i) u
      MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((2+slopeNorm (m^2))*(2/((m-1:ℕ):ℝ)^(k+1)))^2*J:=by
    intro Eerr
    have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
    obtain ⟨ht,htb,htz,_,hθb,hd,_,_,hwidth⟩:=hGeo v hv (1/2) hmid
    obtain ⟨Y,Q,hY,hQ⟩:=solve C.hk C.pars.1 hr hr1 hsm C.hU C.hsc C.hlip C.x₀ C.hmode hd
    have he(z:Z):Dt u v z i=derivWithin (fun t=>F t v (1/2) z i) unit u:=by
      have hdom:(v,(1/2:ℝ),Ψ u z)∈domain p R L b:=⟨htb,htz,by linarith only [hd]⟩
      exact VisitGaussianReadCoordinates.clock_on_tape A f p hr x (hf.of_le (by simp)) hA
        u v (1/2) hu (fun t=>Ψ t z) _ (hΨ u hu z) hdom i
    have h:=VisitGaussianSameOrbitClockSlope.actual C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
      hs hs1 hSmall x N δ C.pars.2.1 hGrade hsm hd Y Q hY hQ ht.1 htb.2 hθb
      A hA₀' (hAt (1/2) hmid) φ Ψ hS hΦ hφ0 hΨ i L k (m^2) m (by positivity)
      (by have hh:=Nat.le_self_pow (by decide:2≠0) m;omega) hmFreq Λ hΛ hΛN hKfreq hLN hΛK hΛB hwidth u hu
    have H:Eerr=(fun z=>derivWithin (fun t=>F t v (1/2) z i) unit u-interpolateSlope (m^2) (fun t=>F t v (1/2) z i) u):=
      funext (fun z=>by dsimp only [Eerr];rw [he z])
    rw [H]
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left hJclock (sq_nonneg _))⟩
  have h6:6≤k:=by dsimp [k];omega
  have hmid:(1/2:ℝ)∈unit:=by norm_num [unit]
  obtain ⟨hV,hS,hU⟩:=VisitGaussianFullSliceBudget.value Γ hm h6 F Dθ Dt hJ
    (fun i u hu v hv c hc=>hGridTime u v c hu hv hc i)
    (fun i u hu v hv c hc=>hHorizontal u v c hu hv hc i)
    (fun i u hu v hv c hc=>(hTilt u v c hu hv hc i).1)
    (fun i u hu v hv=>by
      have h:∀z,derivWithin (fun a=>F u v a z i) unit (1/2)=Dθ u v z i:=
        fun z=>hΔθ u v (1/2) hv hmid z i
      simpa only [h] using (hTilt u v (1/2) hu hv hmid i).2)
    (fun i u hu v hv=>hGridClockSlope u v hu hv i)
  exact ⟨fun u hu v hv c hc=>⟨(hV u hu v hv c hc).1,(hV u hu v hv c hc).2.trans hJabs⟩,
    fun u hu v hv=>⟨(hS u hu v hv).1,(hS u hu v hv).2.trans hJabs⟩,
    fun u hu v hv=>⟨(hU u hu v hv).1,(hU u hu v hv).2.trans hJabs⟩⟩
end
end ColdStartV13.VisitGaussianOffTreeCubePrice
#print axioms ColdStartV13.VisitGaussianOffTreeCubePrice.actual

