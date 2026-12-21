import ColdStartV13.VisitTerminalPhysicalScoreJetPredecessors
import ColdStartV13.VisitTerminalActualRetainedCovariance
namespace ColdStartV13.VisitTerminalOriginalVelocityCovariance
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalActualCompactGain (safeStd)
open ColdStartV13.VisitTerminalRowLikelihood (var post w)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitTerminalPaidPhysical (curr)
open ColdStartV13.VisitTerminalPaidField (lin)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 980000
variable {X K:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- The exact original fixed-(Y,N) physical current covariance is unchanged
by adding the retained reference force to the position score. Its variation
is computed from the same normalized old law, not from an independently
selected per-side Gaussian conditional distribution. -/
theorem actual (g:(X×X)×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (RW RD:(X×K)→L[ℝ]X)(N y o i k:X)(D:ℝ)
    (C:X×K→L[ℝ]X) {s β χ p h m:ℝ}(hm:0<m)(hv:0<var β χ p h)
    (hs:(safeStd s)^2=var β χ p h)
    (hc:∀y' z,s • C (y',z)=β • (RW (N,z)+h • RD (N,z)))
    (hT:TameRatio (fun z:X×K=>g ((z.1,N),z.2)/m) j):
    let gN:=fun z:X×K=>g ((z.1,N),z.2)/m
    let R:=fun z:K=>(RW (N,z),RD (N,z))
    let μ:=fun x:X=>densityLaw (volume:Measure K) (fun u=>gN (x,u)/(∫z:K,gN (x,z)))
    let U:=fun u:K=>fderiv ℝ (log ∘ gN) (y,u) (i,0)
    let V:=fun u:K=>⟪vel β χ p h (R u) o,k⟫_ℝ
    IsProbabilityMeasure (μ y) →
    Measurable U → Measurable V →
    Integrable U (μ y) → Integrable V (μ y) → Integrable (fun z=>U z*V z) (μ y) →
    HasDerivAt (fun t:ℝ=>curr (b:=β) (χ:=χ) (p:=p) (h:=h)
      (μ (y+t • i)) R (fun _=>1) k o)
      (curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ y) R (fun u=>U u+D) k o-
        post (μ y) R β χ p h o (fun u=>U u+D)*
          curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ y) R (fun _=>1) k o) 0:=by
  intro gN R μ U V prob mU mV iU iV iUV
  let _:IsProbabilityMeasure (μ y):=prob
  let W:=fun u:K=>w β χ p h (R u) o
  let P:=fun x:X=>fun F:K→ℝ=>VisitTerminalPositionCovariance.num volume g (x,N)
    (fun u=>W u*F u)/VisitTerminalPositionCovariance.num volume g (x,N) W
  let B:=post (μ y) R β χ p h o
  have gN₀(z:X×K):0<gN z:=div_pos (hg _) hm
  have mR:Measurable R:=by dsimp [R];fun_prop
  have eP(x:X)(F:K→ℝ):post (μ x) R β χ p h o F=P x F:=by
    have H:=(VisitTerminalPhysicalWindowMass.actual gN hT gN₀ C R x hv hs (hc x)).2.1 o F
    dsimp only at H
    rw [H]
    simp only [P,VisitTerminalPositionCovariance.num,W,gN,mul_one]
    have eq(A:K→ℝ):(∫u:K,g ((x,N),u)/m*A u)=(∫u:K,g ((x,N),u)*A u)/m:=by
      rw [←integral_div]
      apply integral_congr_ae
      exact ae_of_all _ (fun u=>by dsimp only;rw [div_mul_eq_mul_div])
    rw [eq,eq,div_div_div_cancel_right₀ hm.ne']
  have uE(u:K):U u=fderiv ℝ (log ∘ g) ((y,N),u) ((i,0),0):=
    (VisitTerminalNNormalizationCancellation.actual g ht.1 hg N y i hm u).2
  have core:HasDerivAt (fun t:ℝ=>P (y+t • i) V)
      (P y (fun z=>U z*V z)-P y V*P y U) 0:=by
    have E:=(VisitTerminalMixedPhysicalFibre.actual g ht RW RD y N o i k hv).1
    have eV : (fun u:K=>inner ℝ k (vel β χ p h (R u) o)) = V :=
      funext (fun u=>real_inner_comm _ _)
    change HasDerivAt (fun t:ℝ=>P (y+t • i) (fun u=>inner ℝ k (vel β χ p h (R u) o)))
      (P y (fun u=>inner ℝ k (vel β χ p h (R u) o)*fderiv ℝ (log ∘ g) ((y,N),u) ((i,0),0))-
        P y (fun u=>inner ℝ k (vel β χ p h (R u) o))*
          P y (fun u=>fderiv ℝ (log ∘ g) ((y,N),u) ((i,0),0))) 0 at E
    have eV' (u:K):inner ℝ k (vel β χ p h (R u) o)=V u:=congrFun eV u
    simpa only [←uE,eV',mul_comm] using E
  have one:B (fun _=>1)=1:=div_self (VisitTerminalRowLikelihood.denom R mR hv o).ne'
  have add:B (fun u=>U u+D)=B U+D:=by
    have H:B (fun u=>1*U u+D*1)=1*B U+D*B (fun _=>1):=
      lin (μ y) R mR hv o U (fun _=>1) mU measurable_const iU (integrable_const _) 1 D
    simpa only [one_mul,mul_one,one] using H
  have addV:B (fun u=>(U u+D)*V u)=B (fun u=>U u*V u)+D*B V:=by
    simp_rw [add_mul]
    simpa only [one_mul] using lin (μ y) R mR hv o (fun u=>U u*V u) V
      (mU.mul mV) mV iUV iV 1 D
  have E:(fun t:ℝ=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ (y+t • i)) R (fun _=>1) k o)=
       (fun t:ℝ=>P (y+t • i) V):=by
    funext t
    simpa only [curr,one_mul,V] using eP (y+t • i) V
  rw [E]
  apply core.congr_deriv
  symm
  change curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ y) R (fun u=>U u+D) k o-
      B (fun u=>U u+D) * curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ y) R (fun _=>1) k o = _
  show B (fun u=>(U u+D)*V u)-B (fun u=>U u+D)*B (fun u=>1*V u)=_
  rw [addV,add]
  simp only [one_mul]
  simp only [show B=P y from funext (eP y)]
  ring
end
end ColdStartV13.VisitTerminalOriginalVelocityCovariance
#print axioms ColdStartV13.VisitTerminalOriginalVelocityCovariance.actual
