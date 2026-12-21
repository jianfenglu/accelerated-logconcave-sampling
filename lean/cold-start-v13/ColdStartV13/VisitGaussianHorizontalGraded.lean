import ColdStartV13.VisitGaussianInitialSignedDonor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import ColdStartV13.VisitGaussianPrecisionInitialBundle
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import ColdStartV13.VisitFreshOrderedLaw
import ColdStartV13.VisitLocalHorizontalJets
import ColdStartV13.VisitHorizontalPhysicalCube
import ColdStartV13.V13SignedAngularMixedPartial
import ColdStartV13.V13SignedAngularTapeInput
open Set Finset MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianGradedScalar
noncomputable section

theorem clock_derivative {p:ℕ} {R v:ℝ} (j:ℕ) (hj:0<j):
    iteratedDeriv j (time p R) v=
      -((alpha p R)^j*((-1:ℝ)^j*((2^p:ℕ).descFactorial j:ℝ)*(1-alpha p R*v)^((2^p:ℕ)-j))):=by
  let m:ℕ:=2^p
  let a:=alpha p R
  let P:=fun y:ℝ=>(1-y)^m
  have hP:ContDiff ℝ j P:=by dsimp [P];fun_prop
  have he:iteratedDeriv j P (a*v)=(-1:ℝ)^j*(m.descFactorial j:ℝ)*(1-a*v)^(m-j):=by
    have h:=congrFun (iteratedDeriv_comp_const_sub j (fun y:ℝ=>y^m) (1:ℝ)) (a*v)
    simpa only [P,smul_eq_mul,iteratedDeriv_pow,mul_assoc] using h
  change iteratedDeriv j (fun y=>1-P (a*y)) v=_
  rw [iteratedDeriv_const_sub hj,iteratedDeriv_neg,iteratedDeriv_comp_const_mul hP];dsimp only;rw [he]

theorem clock_budget {p:ℕ} {R L v:ℝ} (v₀:v∈unit) (j:ℕ) (hj:0<j) (hmj:j≤2^p)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (ham:alpha p R≤1/2):
    |iteratedDeriv j (time p R) v|≤(2*L)^j*(1-time p R v):=by
  let a:=alpha p R
  let m:ℕ:=2^p
  let c:=1-a*v
  have ha:0≤a:=(alpha_bounds p R).1
  have hv:0≤a*v:=mul_nonneg ha v₀.1
  have hc:1/2≤c:=by dsimp only [c];linarith only [mul_le_of_le_one_right ha v₀.2,ham]
  have hc':0≤c:=by linarith
  have hL:0≤L:=(mul_nonneg (by positivity) ha).trans hα
  have hbase:(m:ℝ)*a≤(2*L)*c:=hα.trans (by nlinarith only [mul_le_mul_of_nonneg_left hc hL])
  have hfall:(m.descFactorial j:ℝ)≤(m:ℝ)^j:=by exact_mod_cast m.descFactorial_le_pow j
  have he:|iteratedDeriv j (time p R) v|=a^j*(m.descFactorial j:ℝ)*c^(m-j):=by
    rw [clock_derivative j hj]
    change |-(a^j*((-1:ℝ)^j*(m.descFactorial j:ℝ)*c^(m-j)))|=_
    simp only [abs_neg,abs_mul,abs_pow,abs_one,one_pow,one_mul,abs_of_nonneg ha,abs_of_nonneg hc',abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (m.descFactorial j)),mul_assoc]
  have hh:1-time p R v=c^m:=by change 1-(1-c^m)=c^m;ring
  rw [he,hh]
  calc _≤a^j*(m:ℝ)^j*c^(m-j):=by gcongr
       _=((m:ℝ)*a)^j*c^(m-j):=by rw [mul_pow];ring
       _≤((2*L)*c)^j*c^(m-j):=by gcongr
       _=(2*L)^j*c^m:=by rw [mul_pow,mul_assoc,←pow_add,show j+(m-j)=m by omega]

theorem signed_normalized {p:ℕ} {R L v t θ:ℝ} (hv:v∈unit) (ht:time p R v=t)
    (ht0:0≤t) (ht1:t≤1) (hcut:θ^2≤(1-t^2)/2) (hd:0<1-t^2-θ^2)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (ham:alpha p R≤1/2)
    (j:ℕ) (hj:0<j) (hmj:j≤2^p):
    let c:=Real.sqrt (1-θ^2)
    let ψ:=(1-(t/c)^2)/2
    let z:=fun w=>1/2-time p R w/(ψ*c)
    |iteratedDeriv j z v|≤(8*L)^j:=by
  intro c ψ z
  have hp:0<1-θ^2:=by linarith only [hd,sq_nonneg t]
  have hcpos:0<c:=Real.sqrt_pos.2 hp
  have hc₂:c^2=1-θ^2:=Real.sq_sqrt hp.le
  have hc1:c≤1:=Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have hψ:ψ*c=(1-t^2-θ^2)/(2*c):=by dsimp only [ψ];field_simp;nlinarith only [hc₂]
  have hden:0<ψ*c:=hψ ▸ div_pos hd (by positivity)
  have hdiv:1-t≤4*(ψ*c):=by
    rw [hψ,mul_div_assoc' (4:ℝ)];apply (le_div_iff₀ (by positivity)).2
    have htc:(1-t)*c≤1-t:=mul_le_of_le_one_right (by linarith) hc1
    nlinarith only [htc,hcut,mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hL:0≤L:=(mul_nonneg (by positivity) (alpha_bounds p R).1).trans hα
  have hw:=clock_budget hv j hj hmj hα ham
  change |iteratedDeriv j (fun w=>1/2-time p R w/(ψ*c)) v|≤_
  rw [iteratedDeriv_const_sub hj,iteratedDeriv_neg,abs_neg,iteratedDeriv_div_const,abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).2
  rw [←ht] at hdiv
  calc _≤(2*L)^j*(1-time p R v):=hw
       _≤(2*L)^j*(4*(ψ*c)):=mul_le_mul_of_nonneg_left hdiv (by positivity)
       _≤(4^j*(2*L)^j)*(ψ*c):=by have h: (4:ℝ)^1≤4^j:=pow_le_pow_right₀ (by norm_num) hj;rw [pow_one] at h;nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (show 0≤(2*L)^j by positivity)) hden.le]
       _=(8*L)^j*(ψ*c):=by rw [←mul_pow];ring_nf
end
end ColdStartV13.VisitGaussianGradedScalar
#print axioms ColdStartV13.VisitGaussianGradedScalar.signed_normalized

open Set Finset MeasureTheory
open scoped ContDiff
namespace ColdStartV13.VisitGaussianGradedComposition
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pure graded coordinate change at one physical time. The Gaussian
zero-jet of the force is NOT assumed priced: subtract it at the fixed
evaluation point before using the composition estimate. -/
theorem actual (μ:Measure Ω) (n:ℕ) (hn:0<n) (g:ℝ→Ω→E) (f:ℝ→ℝ) (I J:Set ℝ)
    (hi:UniqueDiffOn ℝ I) (hj:UniqueDiffOn ℝ J) (hm:MapsTo f I J) (x:ℝ) (hx:x∈I)
    (hg:∀z,ContDiffOn ℝ n (fun v=>g v z) J) (hf:ContDiffOn ℝ n f I)
    (D M:ℝ) (hd:0≤D) (hD:∀ (i : ℕ), (1 ≤ i) → (i ≤ n) → ‖iteratedDerivWithin i f I x‖ ≤ D^i)
    (hG:∀i:Fin n,
      let U:=fun z=>iteratedDerivWithin (i.val+1) (fun v=>g v z) J (f x)
      MemLp U 2 μ ∧ (∫z,‖U z‖^2 ∂μ)≤M)
    (hMeas:AEStronglyMeasurable (fun z=>iteratedDerivWithin n (fun t=>g (f t) z) I x) μ):
    let V:=fun z=>iteratedDerivWithin n (fun t=>g (f t) z) I x
    MemLp V 2 μ ∧ (∫z,‖V z‖^2 ∂μ)≤((n.factorial:ℝ)*D^n)^2*((n:ℝ)*M):=by
  intro V
  let U:=fun (i:Fin n) z=>iteratedDerivWithin (i.val+1) (fun v=>g v z) J (f x)
  let S:=fun z=>∑i:Fin n,‖U i z‖^2
  let price:=((n.factorial:ℝ)*D^n)^2
  have hs(z):0≤S z:=by dsimp [S];positivity
  have hU(i:Fin n):Integrable (fun z=>‖U i z‖^2) μ:=(memLp_two_iff_integrable_sq_norm (hG i).1.aestronglyMeasurable).1 (hG i).1
  have hS:Integrable S μ:=integrable_finsetSum univ (fun i _=>hU i)
  have hev(z):‖V z‖^2≤price*S z:=by
    let C:=Real.sqrt (S z)
    let G:=fun v=>-(g (f x) z)+g v z
    have hfG:ContDiffOn ℝ n G J:=contDiffOn_const.add (hg z)
    have hC(i:ℕ)(h:i≤n):‖iteratedFDerivWithin ℝ i G J (f x)‖≤C:=by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      obtain rfl|hi':=Nat.eq_zero_or_pos i
      · simp [G,C,Real.sqrt_nonneg]
      · rw [show G=(fun v=> -g (f x) z+g v z) by rfl,iteratedDerivWithin_const_add hi']
        apply Real.le_sqrt_of_sq_le
        let j:Fin n:=⟨i-1,by omega⟩
        have he:j.val+1=i:=by dsimp [j];omega
        change _≤∑j:Fin n,‖U j z‖^2
        have tmp:=single_le_sum (f:=fun j:Fin n=>‖U j z‖^2) (fun j _=>sq_nonneg _) (mem_univ j)
        simpa only [U,he] using tmp
    have H:=norm_iteratedFDerivWithin_comp_le hfG hf (n:=n) (le_refl _) hj hi hm hx hC
      (fun i h₁ h₂=>by simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] using hD i h₁ h₂)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at H
    change ‖iteratedDerivWithin n (fun t=> -g (f x) z+g (f t) z) I x‖≤_ at H
    rw [iteratedDerivWithin_const_add hn] at H
    change ‖V z‖≤_ at H
    calc _≤((n.factorial:ℝ)*C*D^n)^2:=(sq_le_sq₀ (norm_nonneg _) (by dsimp [C];positivity)).2 H
         _=price*C^2:=by dsimp [price];ring
         _=price*S z:=by rw [show C^2=S z from Real.sq_sqrt (hs z)]
  have hprice:0≤price:=sq_nonneg _
  have hInt:Integrable (fun z=>‖V z‖^2) μ:=by
    apply (hS.const_mul price).mono' (hMeas.norm.pow 2)
    apply ae_of_all; intro z
    change ‖‖V z‖^2‖≤price*S z
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact hev z
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).2 hInt,?_⟩
  have H:=integral_mono hInt (hS.const_mul price) hev
  rw [integral_const_mul] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hprice
  change (∫z,∑i:Fin n,‖U i z‖^2 ∂μ)≤_
  rw [integral_finsetSum univ (fun i _=>hU i)]
  simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>(hG i).2)
end
end ColdStartV13.VisitGaussianGradedComposition
#print axioms ColdStartV13.VisitGaussianGradedComposition.actual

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
open ColdStartV13.VisitLocalHorizontalJets
namespace ColdStartV13.VisitGaussianHorizontalSignedDonor
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)


omit [DecidableEq ι] in
theorem value {U:E→ℝ} {κ a r h θ t:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hh:0<h) (hh1:h≤1) (hθ:h^2+θ^2=1) (ht0:0≤t) (ht:t<h)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (y w g:E) (S:ℝ→E) (h₀:S 0=w)
    (hS:∀t'∈Icc 0 t,HasDerivWithinAt S ((-r) • horizontal
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) y r θ (t',S t')) (Icc 0 t) t')
    (Y Q:Path)
    (hY:Y=affine (r*h) 0 (t/h) (packed ((r*h)⁻¹ • y) g w)+orderedOp (r*h) 0 (t/h) Q)
    (hQ:∀u,Q u=posteriorForce (scaledPotential U a) (width (r*h) 0 (t/h) u) (Y u)):
    Q ⟨1,by norm_num⟩=horizontal (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) y r θ (t,S t):=by
  let F:=scaledPotential U a
  let μ:=gibbs F
  let f:=meanForce μ F
  let T:=fun s:ℝ=>h*s
  let A:=fun s:ℝ=>S (T s)
  have hρ:0<r*h:=mul_pos hr hh
  have hρ1:r*h≤1:=(mul_le_of_le_one_right hr.le hh1).trans hr1
  have hu0:0≤t/h:=div_nonneg ht0 hh.le
  have hu:t/h<1:=(div_lt_one hh).2 ht
  have hd:(t/h)^2<1:=by nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr hu.le),hu]
  have hmap:MapsTo T (Icc 0 (t/h)) (Icc 0 t):=by
    intro s hs;exact ⟨mul_nonneg hh.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hh.le).trans_eq (mul_div_cancel₀ t hh.ne')⟩
  have hfield(s:ℝ):horizontal f y r θ (h*s,S (h*s))=axisForce μ F (r*h) ((r*h) • ((r*h)⁻¹ • y)) s (A s):=by
    have hscale:(h*s)/h=s:=mul_div_cancel_left₀ s hh.ne'
    have hw:r*Real.sqrt (1-(h*s)^2-θ^2)=r*h*Real.sqrt (1-s^2):=by rw [←width_change hh hθ,hscale,mul_assoc]
    simp only [horizontal,axisForce,smul_smul,mul_inv_cancel₀ hρ.ne',one_smul,A,T]
    change f _ _=f _ _;rw [hw,show r*(h*s)=r*h*s by ring]
  have hA:∀s∈Icc 0 (t/h),HasDerivWithinAt A (-(r*h) • axisForce μ F (r*h) ((r*h) • ((r*h)⁻¹ • y)) s (A s)) (Icc 0 (t/h)) s:=by
    intro s hs
    have hT:HasDerivAt T h s:=by simpa [T] using (hasDerivAt_id s).const_mul h
    have H:=((hS _ (hmap hs)).scomp s hT.hasDerivWithinAt hmap)
    change HasDerivWithinAt A (h • ((-r) • horizontal f y r θ (h*s,S (h*s)))) _ _ at H
    rw [hfield,smul_smul,show h*(-r)=-(r*h) by ring] at H
    exact H
  have he:=VisitGaussianVerticalEndpoint.vertical hk ha hρ hρ1 hU hsc hLip x₀ hmode hu0 hd ((r*h)⁻¹ • y) g w Y Q hY hQ A (by simp [A,T,h₀]) hA
  rw [←hfield,mul_div_cancel₀ t hh.ne'] at he
  exact he

omit [DecidableEq ι] in
theorem source {U:E→ℝ} {κ a ρ ψ:ℝ} (hk:1≤κ) (ha:0<a) (hsm:a*3≤1/8) (hρ:0<ρ) (hρ1:ρ≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (n:ℕ) (hn:n≠0):
    ∃Y Q:ℝ×X→Path,(∀v,(signedAngle ψ v)^2<1→∀b:X,Y (v,b)=affine ρ 0 (signedAngle ψ v) b+orderedOp ρ 0 (signedAngle ψ v) (Q (v,b)) ∧
      ∀u,Q (v,b) u=posteriorForce (scaledPotential U a) (width ρ 0 (signedAngle ψ v) u) (Y (v,b) u)) ∧
      ∀v,(signedAngle ψ v)^2<1→∀b:X,ContDiffAt ℝ n Q (v,b):=by
  let b:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF:ContDiff ℝ 1 F:=hU.comp (show ContDiff ℝ 1 (fun v:E=>Real.sqrt a • v) by fun_prop)
  have hL:LipschitzWith b (gradient F):=lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip b
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have he(q:ℝ)(hq:0<q)(y:E):meanForce (gibbs F) F q y=posteriorForce F q y:=meanForce_eq_gradient_smoothed hF hL hInt hq y
  have hG:ContDiffOn ℝ n (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n).congr (fun y hy=>(he _ hy.1 y.2).symm)
  have hforce(q)(hq:0<q)(hqr:q≤ρ):LipschitzWith b (posteriorForce F q):=by
    rw [←funext (he q hq)];exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hρ1)
  obtain ⟨Y,Q,hreg,heq⟩:=SignedAngularJointSeeds.actual_joint_paths (F:=F) (a:=b) (r:=ρ) (t:=0) (ψ:=ψ) n hn hρ hρ1 hsm hG hforce
  refine ⟨Y,Q,?_,?_⟩
  · intro v hv w
    simpa only [SignedAngularMarks.kernel] using heq (v,w) (by simpa only [zero_pow (by decide:2≠0),zero_add] using hv)
  · intro v hv w
    exact (hreg (v,w) (by simpa only [zero_pow (by decide:2≠0),zero_add] using hv)).2
end
end ColdStartV13.VisitGaussianHorizontalSignedDonor
#print axioms ColdStartV13.VisitGaussianHorizontalSignedDonor.value
#print axioms ColdStartV13.VisitGaussianHorizontalSignedDonor.source

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianHorizontalSignedDonor ColdStartV13.VisitGaussianGradedScalar
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.VisitHorizontalJointPrice
open ColdStartV13.VisitGaussianGradedComposition ColdStartV13.VisitLocalHorizontalJets
open ColdStartV13.V13GainPhysicalRows ColdStartV13.SignedAngularTapeInput
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
namespace ColdStartV13.VisitGaussianHorizontalGraded
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

theorem same_spare {U:E→ℝ} {κ a r h θ b ψ:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hh:0<h) (hh1:h≤1) (hθ:h^2+θ^2=1) (_hb:0<b) (hbh:b<h) (hψ:0<ψ)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (S:E×E→ℝ→E)
    (hS:∀p,S p 0=p.2 ∧ ∀t∈Icc (0:ℝ) b,HasDerivWithinAt (S p) ((-r) • horizontal
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) p.1 r θ (t,S p t)) (Icc 0 b) t)
    (Y Q:ℝ×X→Path)
    (hEq:∀v,(signedAngle ψ v)^2<1→∀y:X,
      Y (v,y)=affine (r*h) 0 (signedAngle ψ v) y+orderedOp (r*h) 0 (signedAngle ψ v) (Q (v,y)) ∧
      ∀u,Q (v,y) u=posteriorForce (scaledPotential U a) (width (r*h) 0 (signedAngle ψ v) u) (Y (v,y) u))
    (z:ℝ) (hz:z∈Icc ((1/2:ℝ)-b/(h*ψ)) (1/2)) (x w g:E):
    Q (z,packed ((r*h)⁻¹ • x) g w) ⟨1,by norm_num⟩=
      horizontal (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) x r θ
        (h*signedAngle ψ z,S (x,w) (h*signedAngle ψ z)):=by
  let t:=h*signedAngle ψ z
  have ht:0≤t:=by dsimp only [t,signedAngle];exact mul_nonneg hh.le (mul_nonneg hψ.le (sub_nonneg.mpr hz.2))
  have ht':t≤b:=by
    let v:ℝ:=h*ψ
    have hv:0<v:=mul_pos hh hψ
    have he:1/2-z≤b/v:=by linarith only [hz.1]
    have hq:= (le_div_iff₀ hv).1 he
    dsimp [t,signedAngle,v]
    nlinarith only [hq]
  have hc:t/h=signedAngle ψ z:=mul_div_cancel_left₀ _ hh.ne'
  have hd:0≤t/h:=div_nonneg ht hh.le
  have hd':t/h<1:=(div_lt_one hh).2 (ht'.trans_lt hbh)
  have hD:(signedAngle ψ z)^2<1:=by rw [←hc];nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd'.le),hd']
  have HP:=hEq z hD (packed ((r*h)⁻¹ • x) g w)
  simp only [←hc] at HP
  exact value hk ha hr hr1 hh hh1 hθ ht (ht'.trans_lt hbh) hU hsc hLip x₀ hmode x w g (S (x,w)) (hS _).1
    (fun s hs=>((hS _).2 s (⟨hs.1,hs.2.trans ht'⟩)).mono (fun _ hi=>⟨hi.1,hi.2.trans ht'⟩)) _ _ HP.1 HP.2

/- Remove the truly spare axis before applying the true orbit, without a
loss in native Gaussian moment. The terminal field need not be centered. -/
theorem spare_jet {Q:ℝ×X→Path} {z:ℝ} (J:Set ℝ) (hJ:UniqueDiffOn ℝ J) (hz:z∈J)
    (n:ℕ) (x w g:E)
    (hQ:∀u∈J,Q (u,packed x g w) ⟨1,by norm_num⟩=Q (u,packed x 0 w) ⟨1,by norm_num⟩)
    (hreg:∀y:X,ContDiffAt ℝ n Q (z,y)):
    iteratedDeriv n (fun u=>Q (u,packed x g w) ⟨1,by norm_num⟩) z=
      iteratedDeriv n (fun u=>Q (u,packed x 0 w) ⟨1,by norm_num⟩) z:=by
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ ⟨1,by norm_num⟩
  have hslice(y:X):ContDiffAt ℝ n (fun s=>Q (s,y) ⟨1,by norm_num⟩) z:=by
    have he:ContDiffAt ℝ n (fun w:ℝ=>(w,y)) z:=contDiffAt_id.prodMk contDiffAt_const
    exact ev.contDiff.contDiffAt.comp z ((hreg y).comp z he)
  have H:=iteratedDerivWithin_congr (n:=n) hQ hz
  rwa [iteratedDerivWithin_eq_iteratedDeriv hJ (hslice _) hz,iteratedDerivWithin_eq_iteratedDeriv hJ (hslice _) hz] at H

theorem measurable_jet {Q:ℝ×X→Path} (n:ℕ) (z:ℝ) (hreg:∀y:X,ContDiffAt ℝ n Q (z,y)) (c:E→E) (hc:Measurable c):
    Measurable (fun p:E×E=>iteratedDeriv n (fun u=>Q (u,packed (c p.2) 0 p.1) ⟨1,by norm_num⟩) z):=by
  let q:=fun w:ℝ×X=>Q w ⟨1,by norm_num⟩
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ ⟨1,by norm_num⟩
  have hq(y:X):ContDiffAt ℝ n q (z,y):=ev.contDiff.contDiffAt.comp _ (hreg y)
  have hm:Measurable (fun p:X=>iteratedDeriv n (fun u=>q (u,p)) z):= (continuous_iff_continuousAt.mpr
    (fun y=>(slice_mixed n 0 (f:=q) (by simpa only [Nat.add_zero] using hq y)).continuousAt)).measurable
  have hp:Measurable (fun p:E×E=>packed (c p.2) 0 p.1):=by
    let f:=fun u:E×E=>packed u.1 0 u.2
    have hf:Continuous f:=by
      dsimp only [f,packed];apply (PiLp.continuous_toLp _ _).comp;apply continuous_pi
      rintro ⟨j,i⟩;cases j <;> rename_i j <;> try cases j <;> fun_prop
    exact hf.measurable.comp ((hc.comp measurable_snd).prodMk measurable_fst)
  exact hm.comp hp

/- Condition on the earlier vertical read (a random center), costing no
center dimension or center moment. Then transport by the true Ψ orbit. -/
theorem shifted_jet {Q:ℝ×X→Path} (n:ℕ) (z:ℝ) (hreg:∀y:X,ContDiffAt ℝ n Q (z,y))
    (c:E→E) (hc:Measurable c) (B:ℝ) (i:ι)
    (hspare:∀x w g:E,iteratedDeriv n (fun u=>Q (u,packed x g w) ⟨1,by norm_num⟩) z=
      iteratedDeriv n (fun u=>Q (u,packed x 0 w) ⟨1,by norm_num⟩) z)
    (hcost:∀ x:E,
      let T:=fun p:E×E=>iteratedDeriv n (fun u=>Q (u,packed x p.1 p.2) ⟨1,by norm_num⟩) z i
      MemLp T 2 ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫p,(T p)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B) :
    let J:=fun p:E×E=>iteratedDeriv n (fun u=>Q (u,packed (c p.2) 0 p.1) ⟨1,by norm_num⟩) z i
    MemLp J 2 ((stdGaussian E).prod (stdGaussian E)) ∧ (∫p,(J p)^2 ∂((stdGaussian E).prod (stdGaussian E)))≤B:=by
  intro J
  have hm:Measurable J:=(PiLp.continuous_apply 2 _ i).measurable.comp (measurable_jet n z hreg c hc)
  apply product_price J hm B
  intro g
  have H:=hcost (c g)
  change MemLp (fun w=>J (w,g)) 2 (stdGaussian E) ∧ (∫ w,(J (w,g))^2 ∂stdGaussian E)≤B
  exact VisitGaussianInitialSignedDonor.cut_price _ _ 0 B H.1 H.2 (fun p=>by
    simpa only [pow_zero,one_mul] using congrArg (fun v:E=>v i) (hspare (c g) p.2 p.1).symm)
end
end ColdStartV13.VisitGaussianHorizontalGraded
#print axioms ColdStartV13.VisitGaussianHorizontalGraded.same_spare
#print axioms ColdStartV13.VisitGaussianHorizontalGraded.spare_jet
#print axioms ColdStartV13.VisitGaussianHorizontalGraded.shifted_jet

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianHorizontalSignedDonor ColdStartV13.VisitGaussianGradedScalar
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.VisitHorizontalJointPrice
open ColdStartV13.VisitGaussianGradedComposition ColdStartV13.VisitLocalHorizontalJets
open ColdStartV13.V13GainPhysicalRows ColdStartV13.SignedAngularTapeInput
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
namespace ColdStartV13.VisitGaussianHorizontalGraded
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

theorem lift {U:E→ℝ} {κ a r R L θ b:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (p n:ℕ) (hn:0<n) (hnm:n≤2^p) (v:ℝ) (hv:v∈unit) (d:ι)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (ha':alpha p R≤1/2)
    (hb:0<b) (hb1:b≤1) (hbθ:θ^2≤(1-b^2)/2) (hbd:b^2+θ^2<1)
    (hT:∀v∈unit,time p R v∈Icc (0:ℝ) b)
    (S:E×E→ℝ→E)
    (hS:∀p,S p 0=p.2 ∧ ∀t∈Icc (0:ℝ) b,HasDerivWithinAt (S p) ((-r) • horizontal
      (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) p.1 r θ (t,S p t)) (Icc 0 b) t)
    (y:E→E) (hy:Measurable y)
    (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E))) :
    let h:=Real.sqrt (1-θ^2)
    let t:=time p R v
    let ψ:=(1-(t/h)^2)/2
    let ζ:=fun w=>1/2-time p R w/(ψ*h)
    let J:=Icc ((1/2:ℝ)-b/(h*ψ)) (1/2)
    let F:=scaledPotential U a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    ∀Y Q:ℝ×X→Path,
    (∀s∈J,∀q:X,ContDiffAt ℝ n Q (s,q)) →
    (∀s,(signedAngle ψ s)^2<1→∀q:X,
      Y (s,q)=affine (r*h) 0 (signedAngle ψ s) q+orderedOp (r*h) 0 (signedAngle ψ s) (Q (s,q)) ∧
      ∀u,Q (s,q) u=posteriorForce F (width (r*h) 0 (signedAngle ψ s) u) (Y (s,q) u)) →
    ∀B:ℝ,(∀j:Fin n,∀x:E,let D:=fun z:E×E=>iteratedDeriv (j.val+1) (fun u=>Q (u,packed x z.1 z.2) ⟨1,by norm_num⟩) (ζ v) d
      MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤B) →
    let H:=fun (w:ℝ) (z:E×E)=>horizontal (meanForce (gibbs F) F) (y (Ψ z).2) r θ
      (time p R w,S (y (Ψ z).2,(Ψ z).1) (time p R w)) d
    let D:=fun z=>iteratedDerivWithin n (fun w=>H w z) unit v
    MemLp D 2 Γ ∧ (∫z,(D z)^2 ∂Γ)≤((n.factorial:ℝ)*(8*L)^n)^2*((n:ℝ)*B):=by
  intro h t ψ ζ J F Γ Y Q hs hEq B hCost H D
  have hθpos:0<1-θ^2:=by nlinarith only [hbd,sq_nonneg b]
  have hh:0<h:=Real.sqrt_pos.2 hθpos
  have hh1:h≤1:=Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))
  have hhs:h^2=1-θ^2:=Real.sq_sqrt hθpos.le
  have hbh:b<h:=Real.lt_sqrt_of_sq_lt (by linarith only [hbd])
  have ht:t∈Icc (0:ℝ) b:=hT v hv
  have htn:0≤t/h:=div_nonneg ht.1 hh.le
  have htu:t/h<1:=(div_lt_one hh).2 (ht.2.trans_lt hbh)
  have hψ:0<ψ:=by dsimp only [ψ];nlinarith only [mul_nonneg htn (sub_nonneg.mpr htu.le),htu]
  have hden:0<ψ*h:=mul_pos hψ hh
  have hMap:MapsTo ζ unit J:=by
    intro s hs
    obtain ⟨h₀,h₁⟩:=hT s hs
    change 1/2-time p R s/(ψ*h)∈Set.Icc _ _
    rw [mul_comm ψ h]
    exact ⟨by linarith only [div_le_div_of_nonneg_right h₁ (mul_pos hh hψ).le],
      by linarith only [div_nonneg h₀ (mul_pos hh hψ).le]⟩
  have hζ:ContDiff ℝ n ζ:=by dsimp [ζ,time];fun_prop
  have hi:UniqueDiffOn ℝ unit:=uniqueDiffOn_Icc (by norm_num)
  have hj:UniqueDiffOn ℝ J:=uniqueDiffOn_Icc (by linarith only [div_pos hb (mul_pos hh hψ)])
  have hAt:ζ v∈J:=hMap hv
  have hL:0≤L:=(mul_nonneg (by positivity) (alpha_bounds p R).1).trans hα
  let P:=fun z:E×E=>packed ((r*h)⁻¹ • y (Ψ z).2) 0 (Ψ z).1
  have hp:Measurable P:=by
    let f:=fun w:E×E=>packed ((r*h)⁻¹ • w.2) 0 w.1
    have hf:Continuous f:=by
      dsimp only [f,packed];apply (PiLp.continuous_toLp _ _).comp;apply continuous_pi
      rintro ⟨j,i⟩;cases j <;> rename_i j <;> try cases j <;> fun_prop
    exact hf.measurable.comp (((measurable_fst.comp hΨ.measurable).prodMk (hy.comp (measurable_snd.comp hΨ.measurable))))
  let U:=fun p:ℝ×X=>Q p ⟨1,by norm_num⟩ d
  let G:=fun w z=>U (w,P z)
  have hsU (s:ℝ)(hs':s∈J)(q:X):ContDiffAt ℝ n U (s,q):=by
    let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ ⟨1,by norm_num⟩
    have he:ContDiff ℝ n (fun v:E=>v d):=((PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) d).contDiff)
    exact he.contDiffAt.comp _ (ev.contDiff.contDiffAt.comp _ (hs s hs' q))
  have hG:∀z,ContDiffOn ℝ n (fun w=>G w z) J:=by
    intro z s hs'
    exact (hsU s hs' (P z)).contDiffWithinAt.comp s (contDiffAt_id.prodMk contDiffAt_const).contDiffWithinAt (fun _ _=>mem_univ _)
  have hEqH(z:E×E):EqOn (fun w=>H w z) (fun w=>G (ζ w) z) unit:=by
    intro w hw
    have ht':h*signedAngle ψ (ζ w)=time p R w:=by dsimp [signedAngle,ζ];field_simp;ring
    have HH:=same_spare hk ha hr hr1 hh hh1 (by linarith only [hhs]) hb hbh hψ hU hsc hLip x₀ hmode S hS Y Q hEq
      (ζ w) (hMap hw) (y (Ψ z).2) (Ψ z).1 0
    exact congrArg (fun v:E=>v d) (ht' ▸ HH).symm
  have heq:D=(fun z=>iteratedDerivWithin n (fun w=>G (ζ w) z) unit v):=funext
    (fun z=>iteratedDerivWithin_congr (hEqH z) hv)
  rw [heq]
  have hcomp(q:X):ContDiffAt ℝ n (fun p:ℝ×X=>U (ζ p.1,p.2)) (v,q):=by
    let map:=fun p:ℝ×X=>(ζ p.1,p.2)
    have hm:ContDiffAt ℝ n map (v,q):=((hζ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact (hsU (ζ v) hAt q).comp (v,q) hm
  have hme:Measurable (fun z=>iteratedDerivWithin n (fun w=>G (ζ w) z) unit v):=by
    have hhM:Measurable (fun q:X=>iteratedDeriv n (fun w=>U (ζ w,q)) v):=
      (continuous_iff_continuousAt.mpr (fun q=>(slice_mixed n 0 (f:=fun p:ℝ×X=>U (ζ p.1,p.2))
        (by simpa only [Nat.add_zero] using hcomp q)).continuousAt)).measurable
    have e:(fun z=>iteratedDerivWithin n (fun w=>G (ζ w) z) unit v)=(fun q:X=>iteratedDeriv n (fun w=>U (ζ w,q)) v) ∘ P:=by
      funext z
      have hloc:ContDiffAt ℝ n (fun w=>U (ζ w,P z)) v:=(hcomp (P z)).comp v (contDiffAt_id.prodMk contDiffAt_const)
      exact iteratedDerivWithin_eq_iteratedDeriv hi hloc hv
    rw [e];exact hhM.comp hp
  have hnD:∀ (i : ℕ), (1 ≤ i) → (i ≤ n) → ‖iteratedDerivWithin i ζ unit v‖ ≤ (8*L)^i:=by
    intro i h₁ h₂
    rw [iteratedDerivWithin_eq_iteratedDeriv hi (hζ.contDiffAt.of_le (by exact_mod_cast h₂)) hv,Real.norm_eq_abs]
    have htb:t^2≤b^2:=pow_le_pow_left₀ ht.1 ht.2 2
    exact signed_normalized hv rfl ht.1 (ht.2.trans hb1) (by linarith only [hbθ,htb]) (by linarith only [hbd,htb])
      hα ha' i h₁ (h₂.trans hnm)
  have hBounds(j:Fin n):
      let V:=fun z=>iteratedDerivWithin (j.val+1) (fun s=>G s z) J (ζ v)
      MemLp V 2 Γ ∧ (∫z,‖V z‖^2 ∂Γ)≤B:=by
    intro V
    let η:=j.val+1
    have hη:η≤n:=by dsimp [η];omega
    have hreg(q:X):ContDiffAt ℝ η Q (ζ v,q):=(hs (ζ v) hAt q).of_le (by exact_mod_cast hη)
    have hsp(x w g:E):iteratedDeriv η (fun u=>Q (u,packed x g w) ⟨1,by norm_num⟩) (ζ v)=
        iteratedDeriv η (fun u=>Q (u,packed x 0 w) ⟨1,by norm_num⟩) (ζ v):=by
      apply spare_jet J hj hAt η x w g _ hreg
      intro s hs'
      have hx:(r*h)⁻¹ • ((r*h) • x)=x:=by rw [smul_smul,inv_mul_cancel₀ (mul_pos hr hh).ne',one_smul]
      have h1:=same_spare hk ha hr hr1 hh hh1 (by linarith only [hhs]) hb hbh hψ hU hsc hLip x₀ hmode S hS Y Q hEq
        s hs' ((r*h) • x) w g
      have h0:=same_spare hk ha hr hr1 hh hh1 (by linarith only [hhs]) hb hbh hψ hU hsc hLip x₀ hmode S hS Y Q hEq
        s hs' ((r*h) • x) w 0
      rw [hx] at h1 h0;exact h1.trans h0.symm
    let c:=fun g:E=>(r*h)⁻¹ • y g
    let W:=fun z:E×E=>iteratedDeriv η (fun s=>Q (s,packed (c z.2) 0 z.1) ⟨1,by norm_num⟩) (ζ v) d
    have hc:Measurable c:=hy.const_smul ((r*h)⁻¹)
    have hW:=shifted_jet η (ζ v) hreg c hc B d hsp (hCost j)
    have hm:Measurable W:=(PiLp.continuous_apply 2 _ d).measurable.comp (measurable_jet η (ζ v) hreg c hc)
    have he:V=W ∘ Ψ:=by
      funext z
      have h₀:ContDiffAt ℝ η (fun s=>G s z) (ζ v):=(hsU (ζ v) hAt (P z)).of_le (by exact_mod_cast hη)
        |>.comp (ζ v) (contDiffAt_id.prodMk contDiffAt_const)
      rw [show V z=iteratedDerivWithin η (fun s=>G s z) J (ζ v) from rfl,iteratedDerivWithin_eq_iteratedDeriv hj h₀ hAt]
      let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ ⟨1,by norm_num⟩
      let proj:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) d
      let S:=fun s:ℝ=>Q (s,P z)
      have hR:ContDiffAt ℝ η S (ζ v):=(hreg (P z)).comp (ζ v) (contDiffAt_id.prodMk contDiffAt_const)
      change iteratedDeriv η ((proj.comp ev) ∘ S) (ζ v)=proj (iteratedDeriv η (ev ∘ S) (ζ v))
      simp only [iteratedDeriv,(proj.comp ev).iteratedFDeriv_comp_left hR le_rfl,ev.iteratedFDeriv_comp_left hR le_rfl]
      rfl
    rw [he]
    refine ⟨hW.1.comp_measurePreserving hΨ,?_⟩
    simp only [Function.comp_apply,Real.norm_eq_abs,sq_abs]
    have hh:=integral_map hΨ.aemeasurable ((hm.pow_const 2).aestronglyMeasurable (μ:=Γ.map Ψ))
    rw [hΨ.map_eq] at hh
    exact hh.symm.trans_le hW.2
  have hres:=VisitGaussianGradedComposition.actual Γ n hn G ζ unit J hi hj hMap v hv hG hζ.contDiffOn (8*L) B (by positivity)
       hnD hBounds hme.aestronglyMeasurable
  simpa only [Real.norm_eq_abs,sq_abs] using hres
end
end ColdStartV13.VisitGaussianHorizontalGraded
#print axioms ColdStartV13.VisitGaussianHorizontalGraded.lift


