import ColdStartV13.VisitGaussianClockForce
import ColdStartV13.VisitGaussianClockOrbit
import ColdStartV13.VisitGaussianForceMatrix
import ColdStartV13.V13SignedAngularOriginalReadoutPrice
import ColdStartV13.V13SignedAngularActualReadoutPrice
import ColdStartV13.V13SignedAngularRadiusCancellation
import ColdStartV13.V13SignedAngularInversePrice
import ColdStartV13.V13GainPhysicalSolution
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
namespace ColdStartV13.VisitGaussianClockRMS
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)






/-- Every positive pure clock order of every original solved signed row, for
the actual inverse-Jacobian skew. ODE and preservation hypotheses fix the
stationary orbit but put no condition on higher derivatives or moments. -/
theorem rms {U:E→ℝ} {κ a r s t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2)
    (hsm:a*3≤1/8) (hd:t^2+θ^2<1) (Y Q:X→Path)
    (hY:∀p,Y p=affine r t θ p+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (xgain:E) (out:Option Bool) (p:ℝ) (b:Option Bool×ι) (L n:ℕ) (Λ:ℝ)
    (hΛ:1≤Λ) (hΛ₀:(N:ℝ)≤Λ) (hn:2*n+1≤N) (hN:N≤2*L)
    (hΛK:2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ)
    (hΛB:2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ)
    (hradii:Real.sqrt (1-s^2)/2≤Real.sqrt (1-t^2-θ^2)):
    let ρ:=Real.sqrt (1-s^2)/2
    let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
    let f:=read Q out p xgain b
    ∀ Ψ:ℝ→W→W,(∀ i j z,K i j z= -K j i z)→
      (∀ u∈Icc (0:ℝ) 1,∀ z,HasDerivWithinAt (fun t=>Ψ t z) (vel ρ K (Ψ u z)) (Icc 0 1) u)→
      (∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (gaussian (Bool×ι)) (gaussian (Bool×ι)))→
      ∀u∈Icc (0:ℝ) 1,
      let D:=fun z=>iteratedDerivWithin (n+1) (fun t=>f (Ψ t z)) (Icc 0 1) u
      MemLp D 2 (gaussian (Bool×ι)) ∧ (∫z,(D z)^2 ∂gaussian (Bool×ι))≤
        (16*Λ^4*192^2)^n*(16*Λ^2*192^2*((ρ*a*r)^2*((2*(128*(2*(L:ℝ)+1)))^2))):=by
  intro ρ K f Ψ hsk hΨ hpres u hu
  have ll:0<Λ:=by linarith
  have hsqrt:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hrhosq:ρ^2≤1:=by
    have he:=Real.sq_sqrt hsqrt.le
    dsimp [ρ];nlinarith only [he,sq_nonneg s]
  have hK:=noise_K hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N δ ha1 grade Λ ll hΛK
  have hB:=read_data hk ha hr hr1 hsm hU hsc hLip x₀ hmode hd Y Q hY hQ out p xgain L N Λ ρ ll hρ hradii hN hΛB b
  exact actual_orbit_price hrhosq hΛ (by positivity) K hK.1 hsk f hB.1 hB.2.1 N hΛ₀ hK.2 hB.2.2 Ψ hΨ hpres n hn u hu
end
end ColdStartV13.VisitGaussianClockRMS
#print axioms ColdStartV13.VisitGaussianClockRMS.rms
