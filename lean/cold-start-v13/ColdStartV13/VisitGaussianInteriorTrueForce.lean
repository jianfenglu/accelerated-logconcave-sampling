import ColdStartV13.VisitGaussianHorizontalGraded
import ColdStartV13.VisitFreshOrderedLaw
import ColdStartV13.VisitFreshQuantAngle
import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.GainForwardClock
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.VisitGaussianPureRead
open Set Filter Finset MeasureTheory ProbabilityTheory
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
open ColdStartV13.GainPath ColdStartV13.SignedAngularOrderedLift ColdStartV13.VisitShift ColdStartV13.GainFlow
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open ColdStartV13.VisitInitialLieForce ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open private ColdStartV13.VisitInitialLieForce.jet_smooth ColdStartV13.VisitInitialLieForce.raw_smooth from ColdStartV13.VisitInitialLieForce
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.SignedAngularOrderedLaw
open ColdStartV13.VisitGaussianScalarEndpoints
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal
namespace ColdStartV13.VisitGaussianInteriorTrueForce
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 800000 in
theorem at_prefix {U:E→ℝ} {κ a r t θ b:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (ht:0≤t) (htb:t<b) (hθ:|θ|<b)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (x w g:E)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ y z,A 0 θ y z=z)
    (hA:∀u∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀y z,HasDerivAt (fun v=>A v θ' y z)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (r*Real.sqrt (1-u^2-θ'^2)) (y+(r*u) • A u θ' y z)) u)
    (Y Q:Path) (hY:Y=affine r t θ (packed x w g)+orderedOp r t θ Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r t θ u) (Y u)):
    (∀u:UnitInterval,((u:ℝ) ≤ 1/2) → obs r t θ w g Q u=(w,A (2*θ*u) 0 (r • x) g)) ∧
    (∀u:UnitInterval,((1/2:ℝ) ≤ u) → obs r t θ w g Q u=
      (orderedRead A r (r • x) w g (t*(2*u-1)) θ,A θ 0 (r • x) g)) ∧
    Q ⟨1,by norm_num⟩=orderedForce A (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) r (r • x) w g t θ:=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  let X:=r • x
  let O:=fun u:ℝ=>obs r t θ w g Q (projIcc (0:ℝ) 1 zero_le_one u)
  let I:=Set.Icc (0:ℝ) (1/2)
  let J:=Set.Icc (1/2:ℝ) 1
  let m:UnitInterval:=⟨1/2,by norm_num⟩
  let e:UnitInterval:=⟨1,by norm_num⟩
  have hbb:0<b:=ht.trans_lt htb
  let V:=fun u:ℝ=>(w,A (2*θ*u) 0 X g)
  let G:=A θ 0 X g
  let Z:=fun u:ℝ=>(A (t*(2*u-1)) θ (GainAngleRead.shiftedCenter A r X g θ) w,G)
  have hpQ:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual hk ha hr hr1 hU hsc hLip x₀ hmode hd Y Q hQ
  have dV(u)(hu:u∈I):HasDerivWithinAt V (actualVelocity μ F r X (gainV θ) u (V u)) I u:=by
    have h1:|2*θ*u|<b:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_nonneg hu.1]
      exact (by nlinarith only [mul_le_mul_of_nonneg_left hu.2 (abs_nonneg θ)] : 2 * |θ| * u≤|θ|).trans_lt hθ
    have hdA:=hA (2*θ*u) (abs_lt.1 h1) 0 (Or.inl rfl) X g
    have hT:HasDerivAt (fun v:ℝ=>2*θ*v) (2*θ) u:=by simpa using (hasDerivAt_id u).const_mul (2*θ)
    have hD:=(hasDerivAt_const u w).prodMk (hdA.scomp u hT)
    rw [actualVelocity,gainV_deriv]
    simpa [gainV,vforce,zero_smul,axisForce,V,Function.comp_def,μ,F] using hD.hasDerivWithinAt (s:=I)
  obtain ⟨KV,_,hKV,_⟩:=leg_law hk ha hr hr1 hU hsc hLip x₀ hmode X (gainV θ) (gainV_smooth θ)
    (show (0:ℝ)<1/2 by norm_num) (fun _ hu=>gainV_disk (t:=t) hd hu)
  have dO(u)(hu:u∈I):HasDerivWithinAt O (actualVelocity μ F r X (gainV θ) u (O u)) I u:=
    obs_vertical_ode r t θ x w g F Y Q hY hpQ u hu
  have hStart:dist (V 0) (O 0)=0:=by
    let u:UnitInterval:=⟨0,by norm_num⟩
    have e0:projIcc (0:ℝ) 1 zero_le_one 0=u:=projIcc_of_mem _ u.2
    dsimp [O,V]
    rw [e0,obs_vertical _ _ _ _ _ _ _ (by norm_num [u])]
    simp [u,hA₀]
  have vert(u:UnitInterval)(hu:(u:ℝ)≤1/2):obs r t θ w g Q u=V u:=by
    have hh:=ColdStartV13.GainGlobal.trajectories_gronwall hKV dV dO (u:ℝ) (show (u:ℝ)∈I from ⟨u.2.1,hu⟩)
    rw [hStart,zero_mul,dist_le_zero] at hh
    change V u=obs r t θ w g Q (projIcc 0 1 zero_le_one u) at hh
    rwa [projIcc_of_mem _ u.2,eq_comm] at hh
  have vertM:obs r t θ w g Q m=(w,G):=by
    rw [vert m (by norm_num [m])]
    simp only [m,V,G,show 2*θ*(1/2)=θ by ring]
  have dZ(u)(hu:u∈J):HasDerivWithinAt Z (actualVelocity μ F r X (gainH t θ) u (Z u)) J u:=by
    let v:=t*(2*u-1)
    let Y:=GainAngleRead.shiftedCenter A r X g θ
    have hv₀:0≤v:=mul_nonneg ht (by linarith only [hu.1])
    have hv₁:v≤t:=mul_le_of_le_one_right ht (by linarith only [hu.2])
    have hv':v∈Ioo (-b) b:=⟨by linarith,hv₁.trans_lt htb⟩
    have hT:HasDerivAt (fun w:ℝ=>t*(2*w-1)) (2*t) u:=by
      simpa only [id_eq,mul_one,mul_comm t (2:ℝ)] using ((((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1).const_mul t)
    have hD:=((hA v hv' θ (Or.inr rfl) Y w).scomp u hT).prodMk (hasDerivAt_const u G)
    have hF:pairForce μ F r X (gainH t θ u) (Z u)=meanForce μ F (r*Real.sqrt (1-v^2-θ^2)) (Y+(r*v) • A v θ Y w):=by
      change meanForce μ F (r*radius (v,θ)) (X+r • (v • A v θ Y w+θ • G))=_
      have hR:radius (v,θ)=Real.sqrt (1-v^2-θ^2):=by
        unfold radius;apply congrArg Real.sqrt;ring
      rw [hR]
      apply congrArg (meanForce μ F (r*Real.sqrt (1-v^2-θ^2)))
      change X+r • (v • A v θ Y w+θ • G)=(X+(r*θ) • G)+(r*v) • A v θ Y w
      rw [smul_add,smul_smul,smul_smul]
      abel
    rw [actualVelocity,gainH_deriv,hF,zero_smul]
    exact hD.hasDerivWithinAt
  obtain ⟨KH,_,hKH,_⟩:=leg_law hk ha hr hr1 hU hsc hLip x₀ hmode X (gainH t θ) (gainH_smooth t θ)
    (show (1/2:ℝ)<1 by norm_num) (fun _ hu=>gainH_disk hd hu)
  have eO(u)(hu:u∈J):HasDerivWithinAt O (actualVelocity μ F r X (gainH t θ) u (O u)) J u:=
    obs_horizontal_ode r t θ x w g F Y Q hY hpQ u hu
  have hMid:dist (Z (1/2)) (O (1/2))=0:=by
    have e0:projIcc (0:ℝ) 1 zero_le_one (1/2)=m:=projIcc_of_mem _ m.2
    dsimp [Z,O]
    rw [e0,vertM]
    norm_num [hA₀]
  have horz(u:UnitInterval)(hu:(1/2:ℝ)≤u):obs r t θ w g Q u=Z u:=by
    have hh:=ColdStartV13.GainGlobal.trajectories_gronwall hKH dZ eO (u:ℝ) (show (u:ℝ)∈J from ⟨hu,u.2.2⟩)
    rw [hMid,zero_mul,dist_le_zero] at hh
    change Z u=obs r t θ w g Q (projIcc 0 1 zero_le_one u) at hh
    rwa [projIcc_of_mem _ u.2,eq_comm] at hh
  refine ⟨vert,horz,?_⟩
  have hF:=pairForce_obs r t θ x w g F Y Q hY hpQ e (gainH_eq (t:=t) (θ:=θ) e (by norm_num [e]))
  have hg:gainH t θ e=(t,θ):=by norm_num [gainH,e]
  have hZ:Z e=(orderedRead A r X w g t θ,G):=by norm_num [Z,e,orderedRead]
  rw [horz e (by norm_num [e]),hg,hZ] at hF
  rw [←hF]
  unfold pairForce orderedForce radius orderedRead GainAngleRead.shiftedCenter
  simp only [X,G,smul_add,smul_smul,show 1-(t^2+θ^2)=1-t^2-θ^2 by ring]
  congr 1
  abel
end
end ColdStartV13.VisitGaussianInteriorTrueForce
#print axioms ColdStartV13.VisitGaussianInteriorTrueForce.at_prefix

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.GainSkewScalar
namespace ColdStartV13.VisitGaussianGradedPrimitive
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι

def D (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r R L:ℝ) (x w g:E) (v z:ℝ):E:=
  ∫b in (0:ℝ)..v,gradeWeight p R b • orderedForce A f r x w g (time p R b) (tilt R L z)

/- This is the genuine entire graded primitive on the same original tape.
It is not an interpolation proof, and no transports of separate jets enter. -/
theorem transport (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L b e s:ℝ} (hr:0<r)
    (hb:s<b) (h₀:∀θ x w,A 0 θ x w=w)
    (hA:∀v∈Ioo (-b) b,∀θ,|θ|≤e→∀x w,HasDerivAt (fun u=>A u θ x w)
      ((-r) • f (r*Real.sqrt (1-v^2-θ^2)) (x+(r*v) • A v θ x w)) v)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s)
    (hf:ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (x w g:E) (v:ℝ) (hv:v∈unit) (z:ℝ) (hz:|tilt R L z|≤e):
    D A f p r R L x w g v z=r⁻¹ • (w-orderedRead A r x w g (time p R v) (tilt R L z)):=by
  let θ:=tilt R L z
  let y:=GainAngleRead.shiftedCenter A r x g θ
  let G:=fun u:ℝ=>r⁻¹ • (w-A (time p R u) θ y w)
  let H:=fun u:ℝ=>gradeWeight p R u • orderedForce A f r x w g (time p R u) θ
  have hs₀:0≤s:=(hT v hv).1.trans (hT v hv).2
  have hT'(u)(hu:u∈unit):time p R u∈Ioo (-b) b:=⟨by linarith only [(hT u hu).1,hs₀,hb],(hT u hu).2.trans_lt hb⟩
  have dG(u)(hu:u∈unit):HasDerivAt G (H u) u:=by
    have h:=(hA (time p R u) (hT' u hu) θ hz y w).scomp u (grade_deriv p R u)
    have d:=((hasDerivAt_const u w).sub h).const_smul (r⁻¹)
    change HasDerivAt G _ u at d
    convert d using 1
    have e:r⁻¹*(gradeWeight p R u*r)=gradeWeight p R u:=by field_simp
    simp only [H,orderedForce,orderedRead,y,zero_sub,smul_neg,smul_smul,e,neg_smul,neg_neg]
  have hOE:ContinuousOn (fun u:ℝ=>A (time p R u) θ y w) unit:=by
    let m:ℝ→AngleState E:=fun u=>(time p R u,θ,y,w)
    have hm:Continuous m:=by dsimp [m,time];fun_prop
    exact hAC.continuousOn.comp hm.continuousOn (fun u hu=>⟨hT' u hu,mem_univ _⟩)
  have hR:Continuous (fun u:ℝ=>r*Real.sqrt (1-(time p R u)^2-θ^2)):=by unfold time;fun_prop
  have hU:ContinuousOn H unit:=by
    refine (grade_cont p R).continuousOn.smul (hf.comp (hR.continuousOn.prodMk (continuousOn_const.add ?_)) ?_)
    · have hC:ContinuousOn (fun u:ℝ=>r*time p R u) unit:=by unfold time;fun_prop
      exact hC.smul hOE
    · intro u hu
      exact ⟨mul_pos hr (Real.sqrt_pos.2 (hpos _ (hT' u hu) _ hz)),trivial⟩
  have hle:v≥0:=hv.1
  have hsub:uIcc (0:ℝ) v⊆unit:=by rw [uIcc_of_le hle];exact Icc_subset_Icc_right hv.2
  have dI:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>dG u (hsub hu)) (hU.mono hsub).intervalIntegrable
  have hG₀:G 0=0:=by simp [G,time_zero,h₀]
  rw [hG₀,sub_zero] at dI
  exact dI

theorem signed_at_zero (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ)
    {r R L b e s:ℝ} (hr:0<r) (hs:0<s) (hb:s<b) (he:0<e)
    (h₀:∀θ x w,A 0 θ x w=w)
    (hA:∀v∈Ioo (-b) b,∀θ,|θ|≤e→∀x w,HasDerivAt (fun u=>A u θ x w)
      ((-r) • f (r*Real.sqrt (1-v^2-θ^2)) (x+(r*v) • A v θ x w)) v)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) s)
    (hf:ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hpos:∀v∈Ioo (-b) b,∀θ,|θ|≤e→0<1-v^2-θ^2)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2) (Ioo (-b) b ×ˢ univ))
    (heven:∀t∈Icc (0:ℝ) s,∀θ x w,A t (-θ) x w=A t θ x w)
    (x w g:E) (v:ℝ) (hv:v∈unit):
    HasDerivAt (D A f p r R L x w g v) ((R^2/L) • fderiv ℝ (fun y=>A (time p R v) 0 y w) x g) (1/2:ℝ):=by
  let θ:=tilt R L
  have e₀:θ (1/2)=0:=by simp [θ,tilt]
  have hθ:HasDerivAt θ (-(R^2/L)) (1/2:ℝ):=by
    change HasDerivAt (fun y:ℝ=>(R^2/L)*(1/2-y)) (-(R^2/L)) (1/2)
    simpa only [id_eq,mul_neg,mul_one] using ((hasDerivAt_id (1/2:ℝ)).const_sub (1/2:ℝ)).const_mul (R^2/L)
  have H:=ordered_read_hasDerivAt A (r:=r) hs hb hAC h₀ heven (hT v hv) x w g
  have H':=H.scomp_of_eq (1/2:ℝ) hθ e₀.symm
  have H'':=((hasDerivAt_const (1/2:ℝ) w).sub H').const_smul (r⁻¹)
  have nh:∀ᶠ z in 𝓝 (1/2:ℝ),|θ z|≤e:=by
    have hc:ContinuousAt (fun z=>|θ z|) (1/2:ℝ):=hθ.continuousAt.abs
    exact (hc.eventually_lt continuousAt_const (by simpa only [e₀,abs_zero] using he)).mono (fun _ h=>h.le)
  apply (H''.congr_of_eventuallyEq (nh.mono (fun z hz=>transport A f p hr hb h₀ hA hT hf hpos hAC x w g v hv z hz))).congr_deriv
  simp only [zero_sub,smul_smul]
  have eq:r⁻¹*((-(R^2/L))*r)= -(R^2/L):=by field_simp
  simp only [smul_neg,smul_smul,eq,neg_smul,neg_neg]
end
end ColdStartV13.VisitGaussianGradedPrimitive
#print axioms ColdStartV13.VisitGaussianGradedPrimitive.transport
#print axioms ColdStartV13.VisitGaussianGradedPrimitive.signed_at_zero

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianLiteralClockCancel
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι

theorem derivative_cancel (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (K:E→E→E) (H:E→E) (δ:ℝ) (Ψ:ℝ→E×E→E×E)
    (hΨ:∀u∈unit,∀z,HasDerivAt (fun t=>Ψ t z)
      (let w:=Ψ u z
       δ • (-(fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)),H w.1)) u)
    (z:E×E) (u:ℝ) (hu:u∈unit):
    HasDerivAt (fun t=>φ (Ψ t z).1) (-δ • K (Ψ u z).1 (Ψ u z).2) u:=by
  let w:=Ψ u z
  have h:= (hΨ u hu z).fst
  have h₀:=((hφ.differentiable (by norm_num) w.1).hasFDerivAt.comp_hasDerivAt u h)
  change HasDerivAt (fun t=>φ (Ψ t z).1)
    (fderiv ℝ φ w.1 (δ • (-fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)))) u at h₀
  have he : ((φ:E→E) ∘ φ.symm)=id:=funext fun _=>φ.apply_symm_apply _
  have e:=fderiv_comp (φ w.1)
    (hφ.differentiable (by norm_num) (φ.symm (φ w.1)))
    (hφi.differentiable (by norm_num) (φ w.1))
  rw [he,fderiv_id,φ.symm_apply_apply] at e
  have e' := congrArg (fun L:E→L[ℝ]E=>L (K w.1 w.2)) e
  change K w.1 w.2=fderiv ℝ φ w.1 (fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)) at e'
  rw [map_smul,map_neg,←e',smul_neg] at h₀
  simpa only [neg_smul] using h₀

/- The exact continuous functions matching the tensor quadrature have
zero nodal residual. The high-order fit proof is invoked only afterwards. -/
theorem clock_cancellation (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (K:E→E→E) (hK:Continuous (fun w:E×E=>K w.1 w.2))
    (H:E→E) (hH:Continuous H) {r ψ δ:ℝ} (hr:0<r) (hψ:0<ψ)
    (Ψ:ℝ→E×E→E×E) (h₀:∀z,Ψ 0 z=z)
    (hΨ:∀u∈unit,∀z,HasDerivAt (fun t=>Ψ t z)
      (let w:=Ψ u z
       δ • (-(fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)),H w.1)) u)
    (D C:ℝ→E×E→E)
    (hD:∀u∈unit,∀z,D u z=r⁻¹ • ((Ψ u z).1-φ (Ψ u z).1))
    (hC:∀u∈unit,∀z,C u z=ψ • K (Ψ u z).1 (Ψ u z).2)
    (u:ℝ) (hu:u∈unit) (z:E×E):
    ((Ψ u z).1-z.1=r • (D u z-D 0 z)-(δ/ψ) • (∫s in (0:ℝ)..u,C s z)) ∧
    ((Ψ u z).2-z.2=δ • (∫s in (0:ℝ)..u,H (Ψ s z).1)):=by
  have hz:(0:ℝ)∈unit:=by norm_num [unit]
  have hs:uIcc (0:ℝ) u⊆unit:=by rw [uIcc_of_le hu.1];exact Icc_subset_Icc_right hu.2
  have hcont:ContinuousOn (fun s=>Ψ s z) unit:=HasDerivAt.continuousOn (fun s hs=>hΨ s hs z)
  let RHS:=fun t=>K (Ψ t z).1 (Ψ t z).2
  have hc:ContinuousOn RHS (uIcc (0:ℝ) u) :=(hK.comp_continuousOn hcont).mono hs
  have hc':ContinuousOn (fun t=>H (Ψ t z).1) (uIcc (0:ℝ) u):=(hH.comp_continuousOn hcont.fst).mono hs
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>derivative_cancel φ hφ hφi K H δ
    Ψ hΨ z t (hs ht)) (hc.const_smul (-δ)).intervalIntegrable
  rw [intervalIntegral.integral_smul,h₀] at hFTC
  have hSG:(∫ s in (0:ℝ)..u,C s z)=ψ • (∫s in (0:ℝ)..u,RHS s):=by
    rw [←intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr (fun s ss=>hC s (hs ss) z)
  constructor
  · rw [hD u hu,hD 0 hz,h₀,hSG,smul_sub,smul_smul,smul_smul,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,one_smul]
    rw [show δ/ψ*ψ=δ by field_simp]
    rw [show δ • (∫ s in (0:ℝ)..u,RHS s)= -(φ (Ψ u z).1-φ z.1) by
      rw [←hFTC,neg_smul,neg_neg]]
    abel
  · have H₂:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>(hΨ t (hs ht) z).snd) (hc'.const_smul δ).intervalIntegrable
    change (∫s in (0:ℝ)..u,δ • H (Ψ s z).1)=(Ψ u z).2-(Ψ 0 z).2 at H₂
    rw [intervalIntegral.integral_smul,h₀] at H₂
    exact H₂.symm
end
end ColdStartV13.VisitGaussianLiteralClockCancel
#print axioms ColdStartV13.VisitGaussianLiteralClockCancel.derivative_cancel
#print axioms ColdStartV13.VisitGaussianLiteralClockCancel.clock_cancellation

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianGradedPrimitive ColdStartV13.VisitGaussianLiteralClockCancel
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
namespace ColdStartV13.VisitGaussianExactContinuousRows
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι

theorem vertical (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) {r R L b e:ℝ} (_hr:0<r)
    (hA:∀t∈Ioo (-b) b,∀θ,|θ|≤e→∀x w,HasDerivAt (fun u=>A u θ x w)
      ((-r) • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (hZ:∀z∈unit,tilt R L z∈Ioo (-b) b) (he:0≤e)
    (hA₀:∀θ x w,A 0 θ x w=w)
    (hq:∀x w g:E, ContinuousOn (fun z=>orderedForce A f r x w g 0 (tilt R L z)) unit)
    (x w g:E) (z:ℝ) (hz:z∈unit):
    A (tilt R L z) 0 x g=g+(r*(R^2/L)) • (∫v in (1/2:ℝ)..z,orderedForce A f r x w g 0 (tilt R L v)):=by
  let H:=fun z=>A (tilt R L z) 0 x g
  let Q:=fun z=>orderedForce A f r x w g 0 (tilt R L z)
  have h₀:(1/2:ℝ)∈unit:=by norm_num [unit]
  have hsub:uIcc (1/2:ℝ) z⊆unit:=uIcc_subset_Icc h₀ hz
  have hd(u)(hu:u∈unit):HasDerivAt H ((r*(R^2/L)) • Q u) u:=by
    have hθ:HasDerivAt (tilt R L) (-(R^2/L)) u:=by
      change HasDerivAt (fun y:ℝ=>(R^2/L)*(1/2-y)) (-(R^2/L)) u
      simpa only [id_eq,mul_neg,mul_one] using ((hasDerivAt_id u).const_sub (1/2:ℝ)).const_mul (R^2/L)
    have hf:=hA (tilt R L u) (hZ u hu) 0 (by simpa only [abs_zero] using he) x g
    have h:=hf.scomp u hθ
    change HasDerivAt H _ u at h
    convert h using 1
    simp only [Q,orderedForce,GainAngleRead.shiftedCenter,zero_pow (by decide:2≠0),sub_zero,
      mul_zero,zero_smul,add_zero,smul_smul,neg_mul,mul_neg,neg_neg,mul_comm]
  have hc:ContinuousOn (fun u=>(r*(R^2/L)) • Q u) unit:=(hq x w g).const_smul (r*(R^2/L))
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>hd u (hsub hu)) (hc.mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_smul,show H (1/2)=g by simp [H,tilt,hA₀]] at h
  change H z=g+_
  rw [h];abel

/- Replace all three axes of the physical tensor read by their actual
integrals or point evaluations. The continuous rows reproduce exactly
the ordered observation and preserve the interior center. -/
theorem exact_reads (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r R L:ℝ}
    (x:E) (Ψ:ℝ→E×E→E×E) (δ:ℝ) (z:E×E) (u v c:ℝ) (hu:u∈unit) (hv:v∈unit) (hc:c∈unit)
    (Dfun:ℝ→ℝ→ℝ→E) (Yfun:ℝ→ℝ→E) (dD:ℝ→E)
    (hD:∀t∈unit,∀w∈unit,∀b∈unit,
      r • Dfun t w b=(Ψ t z).1-orderedRead A r x (Ψ t z).1 (Ψ t z).2 (time p R w) (tilt R L b))
    (hV:∀b∈unit,
      (Ψ u z).2+Yfun u b=A (tilt R L b) 0 x (Ψ u z).2)
    (hw:(Ψ u z).1-z.1=r • (Dfun u 1 (1/2)-Dfun 0 1 (1/2))-
      (δ/(R^2/L)) • (∫s in (0:ℝ)..u,dD s))
    (hg:(Ψ u z).2-z.2=δ • (∫s in (0:ℝ)..u,
      orderedForce A f r x (Ψ s z).1 (Ψ s z).2 (time p R 0) (tilt R L (1/2))-
        orderedForce A f r x (Ψ s z).1 (Ψ s z).2 (time p R 1) (tilt R L (1/2)))) :
    let W:=z.1+r • (Dfun u 1 (1/2)-Dfun 0 1 (1/2)-Dfun u v c)-
      (δ/(R^2/L)) • (∫s in (0:ℝ)..u,dD s)
    let G:=z.2+δ • (∫s in (0:ℝ)..u,
      orderedForce A f r x (Ψ s z).1 (Ψ s z).2 (time p R 0) (tilt R L (1/2))-
        orderedForce A f r x (Ψ s z).1 (Ψ s z).2 (time p R 1) (tilt R L (1/2)))+Yfun u c
    W=orderedRead A r x (Ψ u z).1 (Ψ u z).2 (time p R v) (tilt R L c) ∧
    G=A (tilt R L c) 0 x (Ψ u z).2:=by
  intro W G
  constructor
  · simp only [W,smul_sub]
    rw [show r • Dfun u 1 (1/2)-r • Dfun 0 1 (1/2)=r • (Dfun u 1 (1/2)-Dfun 0 1 (1/2)) by rw [smul_sub]]
    rw [show z.1+(r • (Dfun u 1 (1/2)-Dfun 0 1 (1/2))-r • Dfun u v c)-
      (δ/(R^2/L)) • (∫s in (0:ℝ)..u,dD s)=z.1+(r • (Dfun u 1 (1/2)-Dfun 0 1 (1/2))-
      (δ/(R^2/L)) • (∫s in (0:ℝ)..u,dD s))-r • Dfun u v c by abel]
    rw [←hw,hD u hu v hv c hc];abel
  · dsimp only [G]
    rw [←hg,show z.2+((Ψ u z).2-z.2)=(Ψ u z).2 by abel]
    exact hV c hc
end
end ColdStartV13.VisitGaussianExactContinuousRows
#print axioms ColdStartV13.VisitGaussianExactContinuousRows.vertical
#print axioms ColdStartV13.VisitGaussianExactContinuousRows.exact_reads

open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.GainAngleFlow ColdStartV13.GainForwardClock ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
namespace ColdStartV13.VisitGaussianCommonActualAngle
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι

theorem inverse_chart {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0<s) (hs1:s<1) (x:E) (φ:E≃E)
    (S:E×E→ℝ→E) (hφ:∀w,φ w=S (x,w) s)
    (hS:∀p,S p 0=p.2 ∧ ∀t∈Icc (0:ℝ) s,HasDerivWithinAt (S p)
       (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (S p t)) (Icc 0 s) t):
    ContDiff ℝ 1 φ.symm:=by
  let F:=scaledPotential U a
  let f:=meanForce (gibbs F) F
  let K:NNReal:=⟨a,ha.le⟩
  have hK(q:ℝ)(hq:0<q)(hr':q≤r):LipschitzWith K (f q):=actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hr'.trans hr1)
  obtain ⟨A,hA,_,hAI⟩:=v13_scalar_skew_weak_stationary hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  obtain ⟨ψ,hψ,_,hc,_⟩:=hAI s (right_mem_Icc.2 hs.le) x
  have hpath:=axis_paths_agree S A f hr hs hs1 K hK hS hA
  have e:φ=ψ:=by
    apply Equiv.ext
    intro z
    exact (hφ z).trans ((hpath (x,z) s (right_mem_Icc.2 hs.le)).trans (hψ z).symm)
  exact e.symm ▸ hc

/- Select the regular signed A, inverse scalar chart and original Ψ
simultaneously. Evenness is essential at exactly zero signed angle. -/
theorem actual {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hs:0<s) (hs1:s<1) (x:E) (δ:ℝ):
    let F:=scaledPotential U a
    let μ:=gibbs F
    let f:=meanForce μ F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let b:=(s+1)/2
    let e:=(1-s)/16
    ∃ A:ℝ→ℝ→E→E→E,(∀θ y w,A 0 θ y w=w) ∧
      ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-b) b ×ˢ univ) ∧
      (∀t∈Icc (0:ℝ) s,∀θ y w,A t (-θ) y w=A t θ y w) ∧
      (∀t∈Ioo (-b) b,∀θ,|θ|≤e→0<1-t^2-θ^2) ∧
      (∀t∈Ioo (-b) b,∀θ,|θ|≤e→∀y w,HasDerivAt (fun v=>A v θ y w)
         (-r • f (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t) ∧
      ∃φ:E≃E,(∀w,φ w=A s 0 x w) ∧ ContDiff ℝ 1 φ ∧ ContDiff ℝ 1 φ.symm ∧
        let K:=fun w g=>fderiv ℝ (fun y=>A s 0 y w) x g
        let H:=fun w=>f r x-axisForce μ F r x s (φ w)
        ∃ Ψ:ℝ→E×E→E×E,(∀z,Ψ 0 z=z) ∧
          ∀ u∈unit,MeasurePreserving (Ψ u) Γ Γ ∧
            ∀z,HasDerivAt (fun t=>Ψ t z)
              (let w:=Ψ u z
               δ • (-(fderiv ℝ φ.symm (φ w.1) (K w.1 w.2)),H w.1)) u:=by
  intro F μ f Γ b e
  let c:NNReal:=⟨a,ha.le⟩
  have hc(q:ℝ)(hq:0<q)(hqr:q≤r):LipschitzWith c (f q):=actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e',b',he',hb',he,hb,A,hAC,hA₀,hEv,hPos,hDt⟩:=
    VisitFreshQuantAngle.same_explicit_tube hr hs hs1 f (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1) c hc
  change e'=e at he';change b'=b at hb';subst e';subst b'
  obtain ⟨S,φ,hφ,hS,hR,_,_,Ψ,hΨ₀,_,hΨ⟩:=VisitFreshSkewOrbit.physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
  have hAA (p:E×E):(A 0 0 p.1 p.2=p.2) ∧ ∀ t∈Icc (0:ℝ) s,HasDerivWithinAt (fun v=>A v 0 p.1 p.2)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • A t 0 p.1 p.2)) (Icc 0 s) t:=by
    refine ⟨hA₀ 0 _ _,?_⟩
    intro t ht
    have h:=hDt t ⟨by linarith only [hs,hb,ht.1],ht.2.trans_lt hb⟩ 0 (by simpa using he.le) p.1 p.2
    simpa only [zero_pow (by decide:2≠0),sub_zero] using h.hasDerivWithinAt
  let B:=fun (p:E×E) t=>A t 0 p.1 p.2
  have hag:=axis_paths_agree S B f hr hs hs1 c hc hS hAA
  have e(x w:E):S (x,w) s=A s 0 x w:=hag (x,w) s (right_mem_Icc.2 hs.le)
  refine ⟨A,hA₀,hAC,hEv,hPos,hDt,φ,fun w=>(hφ w).trans (e x w),hR.of_le (by norm_num),
    inverse_chart hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x φ S hφ hS,?_⟩
  intro K H
  refine ⟨Ψ,hΨ₀,fun u hu=>⟨⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩,?_⟩⟩
  intro z
  have heq(w:E):(fun y=>S (y,w) s)=(fun y=>A s 0 y w):=funext fun y=>e y w
  simpa only [K,H,heq,neg_apply,ContinuousLinearMap.comp_apply] using ((hΨ u hu).2.2 z).1

end
end ColdStartV13.VisitGaussianCommonActualAngle
#print axioms ColdStartV13.VisitGaussianCommonActualAngle.inverse_chart
#print axioms ColdStartV13.VisitGaussianCommonActualAngle.actual


namespace ColdStartV13.VisitGaussianInteriorTrueForce
open ColdStartV13.GainAngleRead ColdStartV13.SignedAngularOrderedLift
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

theorem center {U:E→ℝ} {κ a r t θ b:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (ht:0≤t) (htb:t<b) (hθ:|θ|<b) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (hd:t^2+θ^2<1) (x w g:E)
    (A:ℝ→ℝ→E→E→E) (hA₀:∀θ y z,A 0 θ y z=z)
    (hA:∀u∈Ioo (-b) b,∀θ',θ'=0 ∨ θ'=θ→∀y z,HasDerivAt (fun v=>A v θ' y z)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (r*Real.sqrt (1-u^2-θ'^2)) (y+(r*u) • A u θ' y z)) u)
    (Y Q:Path) (hY:Y=affine r t θ (packed (r⁻¹ • x) w g)+orderedOp r t θ Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width r t θ u) (Y u)):
    Y ⟨1,by norm_num⟩=x+(r*t) • orderedRead A r x w g t θ+(r*θ) • A θ 0 x g ∧
    Q ⟨1,by norm_num⟩=orderedForce A (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) r x w g t θ:=by
  let o:UnitInterval:=⟨1,by norm_num⟩
  have hx:r • (r⁻¹ • x)=x:=by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  obtain ⟨_,hO,hF⟩:=at_prefix hk ha hr hr1 ht htb hθ hU hsc hLip x₀ hmode hd (r⁻¹ • x) w g A hA₀ hA Y Q hY hQ
  rw [hx] at hO hF
  refine ⟨?_,hF⟩
  have hp:=center_of_obs r t θ (r⁻¹ • x) w g Y Q hY o
  rw [hO o (by norm_num [o]),hx] at hp
  simpa [o,orderedGain,vertRamp,horizRamp,smul_add,smul_smul,add_assoc,show (2:ℝ)-1=1 by norm_num] using hp
end
end ColdStartV13.VisitGaussianInteriorTrueForce
#print axioms ColdStartV13.VisitGaussianInteriorTrueForce.center

