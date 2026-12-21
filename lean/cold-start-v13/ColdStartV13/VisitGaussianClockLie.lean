import ColdStartV13.VisitGaussianClockData
import ColdStartV13.V13SignedAngularSkewRule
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
open ColdStartV13.VisitGaussianClockData ColdStartV13.SignedAngularSkewRule
open ColdStartV13.VisitAllGaussianEnergy
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.VisitGaussianClockLie
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×ι)





def vel {γ:Type} [Fintype γ] [DecidableEq γ] (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix γ) (z:V γ):V γ:=
 ∑ i,(ρ^2*divergence (K i) z) • basisDir i

theorem flux_directional (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix ι) (hK:∀i j,Good (K i j))
    (hsk:∀ i j z,K i j z= -K j i z) (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (z:E):
    flux ρ K (grad ρ f) z=fderiv ℝ f z (vel ρ K z):=by
  let H:=fun i (v:E)=>∑ j,partialD j f v*K j i v
  have hG(j:ι):ContDiff ℝ ∞ (partialD j f):=
    (ContinuousLinearMap.apply ℝ ℝ (basisDir j)).contDiff.comp (hf.fderiv_right (by simp))
  have hH (i:ι):ContDiff ℝ ∞ (H i):=ContDiff.sum (fun j _=>(hG j).mul (hK j i).smooth)
  have he (i:ι):act K (grad ρ f) i=fun v=>ρ*H i v:=by
    funext y;unfold act H grad;rw [mul_sum];apply sum_congr rfl;intro j _;ring
  have hd:divergence (act K (grad ρ f)) z=ρ*divergence H z:=by
    unfold divergence adjoint
    rw [mul_sum];apply sum_congr rfl;intro i _
    rw [he,ColdStartV13.GaussianSobolevGrowth.partial_const_mul i z ((hH i).differentiable (by simp) z) ρ];ring
  have hs:=noiseDiv_skew_pullback univ K f z (hf.of_le (by simp)).contDiffAt
    (fun j _ i _=>(hK j i).smooth.differentiable (by simp) z) (fun j _ i _=>hsk j i z)
  change divergence H z=∑ j,partialD j f z*divergence (K j) z at hs
  change ρ*divergence (act K (grad ρ f)) z=fderiv ℝ f z (∑ i,(ρ^2*divergence (K i) z) • basisDir i)
  rw [hd,hs,map_sum,mul_sum]
  simp_rw [map_smul,smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  unfold partialD;ring

/-- Actual derivatives on a closed orbit, rather than a formal Lie polynomial.
Only the first-order autonomous ODE of the orbit is used. -/
theorem orbit (ρ:ℝ) (K:ColdStartV13.VisitGaussianClockPowers.Matrix ι) (hK:∀ i j,Good (K i j))
    (hsk:∀ i j z,K i j z= -K j i z) (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (hg:∀i,Good (grad ρ f i))
    (Ψ:ℝ→E) (hΨ:∀u∈Icc (0:ℝ) 1,HasDerivWithinAt Ψ (vel ρ K (Ψ u)) (Icc 0 1) u)
    (n:ℕ)(u:ℝ)(hu:u∈Icc (0:ℝ) 1):
    iteratedDerivWithin (n+1) (fun t=>f (Ψ t)) (Icc 0 1) u=powers ρ K (grad ρ f) n (Ψ u):=by
  have hs:UniqueDiffOn ℝ (Icc (0:ℝ) 1):=uniqueDiffOn_Icc zero_lt_one
  induction n generalizing u with
  | zero=>
    rw [iteratedDerivWithin_succ];simp only [iteratedDerivWithin_zero]
    exact ((hf.differentiable (by simp) (Ψ u)).hasFDerivAt.comp_hasDerivWithinAt u (hΨ u hu)).derivWithin (hs u hu) |>.trans (flux_directional ρ K hK hsk f hf _).symm
  | succ n ih=>
    rw [iteratedDerivWithin_succ]
    let P:=powers ρ K (grad ρ f) n
    have hp:Good P:=powers_good ρ K hK _ hg n
    rw [derivWithin_congr (fun t ht=>ih t ht) (ih u hu)]
    exact ((hp.smooth.differentiable (by simp) (Ψ u)).hasFDerivAt.comp_hasDerivWithinAt u (hΨ u hu)).derivWithin (hs u hu) |>.trans (flux_directional ρ K hK hsk P hp.smooth _).symm
end
end ColdStartV13.VisitGaussianClockLie
#print axioms ColdStartV13.VisitGaussianClockLie.flux_directional
#print axioms ColdStartV13.VisitGaussianClockLie.orbit
